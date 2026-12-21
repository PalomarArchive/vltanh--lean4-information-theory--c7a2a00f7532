module

public import InformationTheory.Channels.Indecomposable
public import InformationTheory.Sources.Unifilar
public import Mathlib.Data.Set.Finite.List

/-! # Independent blocks sent over an indecomposable channel

Let `m(w)` be the probability that a source produces first the letters `w`. The source of
independent blocks (`UnifilarSource.independentBlocks`) produces blocks of `N` letters, each with
the law of the first `N` letters of that source, independently of one another. It is unifilar: its
state is the sequence `l` of the letters of the present block already produced, `|l| < N`; in the
state `l` the letter `a` has the probability `m(l a) / m(l)`, and when the block is complete the
state is the empty sequence again. Every state leads to the empty sequence.

For independent blocks, the mutual information of the inputs and outputs of two successive blocks is
at least the mutual information of the first block plus the mean, over the first input block `x₁`, of
that of the second block, the channel starting with the law of its state after `x₁`:
`I(x₁ x₂; y₁ y₂) ≥ I(x₁; y₁) + I(x₂; y₂ | x₁)`, since conditioning does not increase entropy. So `b`
blocks carry at least `b c` when one block carries at least `c` from every initial law of the state
of the channel. For an indecomposable channel and long blocks, the information carried by one block
depends on that law by at most `δ N`. Hence every rate of transmission approached by a source along
some lengths, from some initial law, is reached up to `δ` by a source of independent blocks, from
every initial law of the state of the channel (Gallager, *Information Theory and Reliable
Communication*, 1968, Section 4.6).

## Main definitions

* `FiniteStateChannel.outputStateProbFrom`: the probability of an output block and of the state
  reached after it.
* `UnifilarSource.relabel`: a unifilar source with its states renamed.
* `UnifilarSource.independentBlocks`

## Main results

* `mutualInfo_add_sum_mutualInfo_le`: `I(x₁ x₂; y₁ y₂) ≥ I(x₁; y₁) + I(x₂; y₂ | x₁)`.
* `FiniteStateChannel.mutualInfo_append_ge`: two successive independent blocks.
* `UnifilarSource.probFrom_independentBlocks`
* `FiniteStateChannel.IsIndecomposable.exists_independentBlocks_ge`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

section TwoBlocks

/-- The mutual information does not change under a relabelling of both coordinates. -/
theorem mutualInfo_comp_equiv {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] (e : α' ≃ α) (e' : β' ≃ β) {q : α × β → ℝ} (hq : ∀ ab, 0 ≤ q ab) :
    mutualInfo (fun ab : α' × β' ↦ q (e ab.1, e' ab.2)) = mutualInfo q := by
  rw [mutualInfo_eq_entropy_add (fun ab ↦ hq _), mutualInfo_eq_entropy_add hq]
  have h1 : marginalFst (fun ab : α' × β' ↦ q (e ab.1, e' ab.2)) = fun a ↦ marginalFst q (e a) :=
    funext fun a ↦ e'.sum_comp fun b ↦ q (e a, b)
  have h2 : marginalSnd (fun ab : α' × β' ↦ q (e ab.1, e' ab.2)) = fun b ↦ marginalSnd q (e' b) :=
    funext fun b ↦ e.sum_comp fun a ↦ q (a, e' b)
  have h3 : entropy (fun ab : α' × β' ↦ q (e ab.1, e' ab.2)) = entropy q :=
    entropy_comp_equiv (e.prodCongr e') q
  rw [h1, h2, h3, entropy_comp_equiv e (marginalFst q), entropy_comp_equiv e' (marginalSnd q)]

/-- Strong subadditivity: `H(c, a, b) + H(a) ≤ H(c, a) + H(a, b)`. -/
theorem entropy_add_entropy_le_of_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {q : γ → α → β → ℝ} (hq : ∀ c a b, 0 ≤ q c a b) :
    entropy (fun w : (γ × α) × β ↦ q w.1.1 w.1.2 w.2) + entropy (fun a ↦ ∑ b, ∑ c, q c a b) ≤
      entropy (fun w : γ × α ↦ ∑ b, q w.1 w.2 b) + entropy (fun w : α × β ↦ ∑ c, q c w.1 w.2) := by
  have h := condEntropy_le_condEntropy_sum hq
  rw [condEntropy_eq_entropy_sub (p := fun w : (γ × α) × β ↦ q w.1.1 w.1.2 w.2) fun _ ↦ hq _ _ _,
    condEntropy_eq_entropy_sub (p := fun w : α × β ↦ ∑ c, q c w.1 w.2)
      fun _ ↦ sum_nonneg fun _ _ ↦ hq _ _ _] at h
  have h1 : marginalFst (fun w : (γ × α) × β ↦ q w.1.1 w.1.2 w.2) =
      fun w : γ × α ↦ ∑ b, q w.1 w.2 b := rfl
  have h2 : marginalFst (fun w : α × β ↦ ∑ c, q c w.1 w.2) = fun a ↦ ∑ b, ∑ c, q c a b := rfl
  rw [h1, h2] at h
  linarith

private theorem sum_mul_entropy_eq {ι β : Type*} [Fintype ι] [Fintype β] {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) {p : ι → β → ℝ} (hp : ∀ i, (∀ b, 0 ≤ p i b) ∧ ∑ b, p i b = 1) :
    ∑ i, c i * entropy (p i) = entropy (fun x : ι × β ↦ c x.1 * p x.1 x.2) - entropy c := by
  rw [← condEntropy_mixture c p fun i ↦ (hp i).2,
    condEntropy_eq_entropy_sub fun x ↦ mul_nonneg (hc _) ((hp _).1 _)]
  congr 2
  funext i
  simp [marginalFst, ← mul_sum, (hp i).2]

/-- **Two successive blocks.** For a joint law `p` of `((x₁, x₂), (y₁, y₂))`, with `P₁` the law of
`x₁` and `q x₁` the law of `(x₂, y₂)` given `x₁`, `I(x₁; y₁) + I(x₂; y₂ | x₁) ≤ I(x₁ x₂; y₁ y₂)`.
Proof by two applications of strong subadditivity: `H(y₂ | y₁) ≥ H(y₂ | x₁ y₁)` and
`H(x₂ | x₁ y₂) ≥ H(x₂ | x₁ y₁ y₂)`. -/
theorem mutualInfo_add_sum_mutualInfo_le {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [Fintype B₁] [Fintype B₂] {p : (A₁ × A₂) × (B₁ × B₂) → ℝ} (hp : ∀ w, 0 ≤ p w)
    {P₁ : A₁ → ℝ} (hP₁ : ∀ a, 0 ≤ P₁ a) {q : A₁ → A₂ × B₂ → ℝ}
    (hq : ∀ a, (∀ w, 0 ≤ q a w) ∧ ∑ w, q a w = 1)
    (hqp : ∀ a₁ a₂ b₂, ∑ b₁, p ((a₁, a₂), (b₁, b₂)) = P₁ a₁ * q a₁ (a₂, b₂)) :
    mutualInfo (fun w : A₁ × B₁ ↦ ∑ a₂, ∑ b₂, p ((w.1, a₂), (w.2, b₂))) +
      ∑ a, P₁ a * mutualInfo (q a) ≤ mutualInfo p := by
  -- the entropies of the marginal laws
  set h12 := entropy (marginalFst p)
  set hBB := entropy (marginalSnd p)
  set hA1 := entropy P₁
  set hB1 := entropy fun b₁ : B₁ ↦ ∑ b₂, ∑ a₁, ∑ a₂, p ((a₁, a₂), (b₁, b₂))
  set hA1B1 := entropy fun w : A₁ × B₁ ↦ ∑ b₂, ∑ a₂, p ((w.1, a₂), (w.2, b₂))
  set hABB := entropy fun w : (A₁ × B₁) × B₂ ↦ ∑ a₂, p ((w.1.1, a₂), (w.1.2, w.2))
  set hA1B2 := entropy fun w : A₁ × B₂ ↦ ∑ a₂, ∑ b₁, p ((w.1, a₂), (b₁, w.2))
  set hAAB := entropy fun w : (A₁ × B₂) × A₂ ↦ ∑ b₁, p ((w.1.1, w.2), (b₁, w.1.2))
  have s1 : hABB + hB1 ≤ hA1B1 + hBB := by
    have h := entropy_add_entropy_le_of_three
      (q := fun (a₁ : A₁) (b₁ : B₁) (b₂ : B₂) ↦ ∑ a₂, p ((a₁, a₂), (b₁, b₂)))
      fun a₁ b₁ b₂ ↦ sum_nonneg fun a₂ _ ↦ hp _
    have h2 : (fun w : B₁ × B₂ ↦ ∑ a₁, ∑ a₂, p ((a₁, a₂), (w.1, w.2))) = marginalSnd p :=
      funext fun w ↦ (Fintype.sum_prod_type fun a : A₁ × A₂ ↦ p (a, w)).symm
    rw [h2] at h
    exact h
  have s2 : entropy p + hA1B2 ≤ hABB + hAAB := by
    have h := entropy_add_entropy_le_of_three
      (q := fun (b₁ : B₁) (w : A₁ × B₂) (a₂ : A₂) ↦ p ((w.1, a₂), (b₁, w.2)))
      fun b₁ w a₂ ↦ hp _
    let e : (B₁ × (A₁ × B₂)) × A₂ ≃ (A₁ × A₂) × (B₁ × B₂) :=
      { toFun := fun w ↦ ((w.1.2.1, w.2), (w.1.1, w.1.2.2))
        invFun := fun w ↦ ((w.2.1, (w.1.1, w.2.2)), w.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e' : B₁ × (A₁ × B₂) ≃ (A₁ × B₁) × B₂ :=
      { toFun := fun w ↦ ((w.2.1, w.1), w.2.2)
        invFun := fun w ↦ (w.1.2, (w.1.1, w.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 : entropy (fun w : (B₁ × (A₁ × B₂)) × A₂ ↦ p ((w.1.2.1, w.2), (w.1.1, w.1.2.2))) =
        entropy p := entropy_comp_equiv e p
    have h2 : entropy (fun w : B₁ × (A₁ × B₂) ↦ ∑ a₂, p ((w.2.1, a₂), (w.1, w.2.2))) = hABB :=
      entropy_comp_equiv e' fun w : (A₁ × B₁) × B₂ ↦ ∑ a₂, p ((w.1.1, a₂), (w.1.2, w.2))
    rw [h1, h2] at h
    exact h
  -- the mutual information of the first block
  have hsum1 : ∀ a₁, P₁ a₁ = ∑ a₂, ∑ b₂, ∑ b₁, p ((a₁, a₂), (b₁, b₂)) := fun a₁ ↦ by
    simp_rw [hqp, ← mul_sum]
    rw [← Fintype.sum_prod_type (q a₁), (hq a₁).2, mul_one]
  have i1 : mutualInfo (fun w : A₁ × B₁ ↦ ∑ a₂, ∑ b₂, p ((w.1, a₂), (w.2, b₂))) =
      hA1 + hB1 - hA1B1 := by
    rw [mutualInfo_eq_entropy_add fun w ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hp _]
    have e1 : marginalFst (fun w : A₁ × B₁ ↦ ∑ a₂, ∑ b₂, p ((w.1, a₂), (w.2, b₂))) = P₁ := by
      funext a₁
      rw [hsum1]
      simp only [marginalFst]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun a₂ _ ↦ Finset.sum_comm
    have e2 : marginalSnd (fun w : A₁ × B₁ ↦ ∑ a₂, ∑ b₂, p ((w.1, a₂), (w.2, b₂))) =
        fun b₁ ↦ ∑ b₂, ∑ a₁, ∑ a₂, p ((a₁, a₂), (b₁, b₂)) := by
      funext b₁
      simp only [marginalSnd]
      rw [Finset.sum_comm' (t' := univ) (s' := fun _ ↦ univ) (by simp)]
      refine Eq.trans ?_ (Finset.sum_comm.trans (sum_congr rfl fun a₁ _ ↦ Finset.sum_comm)).symm
      exact Finset.sum_comm
    have e3 : (fun w : A₁ × B₁ ↦ ∑ a₂, ∑ b₂, p ((w.1, a₂), (w.2, b₂))) =
        fun w ↦ ∑ b₂, ∑ a₂, p ((w.1, a₂), (w.2, b₂)) := funext fun w ↦ Finset.sum_comm
    rw [e1, e2, e3]
  -- the mean mutual information of the second block
  have i2 : ∑ a, P₁ a * mutualInfo (q a) = h12 + hA1B2 - hAAB - hA1 := by
    have t0 : ∀ a, P₁ a * mutualInfo (q a) = P₁ a * entropy (marginalFst (q a)) +
        P₁ a * entropy (marginalSnd (q a)) - P₁ a * entropy (q a) := fun a ↦ by
      rw [mutualInfo_eq_entropy_add (hq a).1]; ring
    simp_rw [t0]
    rw [sum_sub_distrib, sum_add_distrib, sum_mul_entropy_eq hP₁ fun a ↦ marginalFst_isProb (hq a),
      sum_mul_entropy_eq hP₁ fun a ↦ marginalSnd_isProb (hq a), sum_mul_entropy_eq hP₁ hq]
    have e1 : (fun x : A₁ × A₂ ↦ P₁ x.1 * marginalFst (q x.1) x.2) = marginalFst p := by
      funext x
      simp only [marginalFst, mul_sum, ← hqp]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have e2 : (fun x : A₁ × B₂ ↦ P₁ x.1 * marginalSnd (q x.1) x.2) =
        fun w ↦ ∑ a₂, ∑ b₁, p ((w.1, a₂), (b₁, w.2)) := by
      funext x
      simp only [marginalSnd, mul_sum, ← hqp]
    let e : (A₁ × B₂) × A₂ ≃ A₁ × (A₂ × B₂) :=
      { toFun := fun w ↦ (w.1.1, (w.2, w.1.2))
        invFun := fun w ↦ ((w.1, w.2.2), w.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have e3 : entropy (fun x : A₁ × (A₂ × B₂) ↦ P₁ x.1 * q x.1 x.2) = hAAB := by
      rw [← entropy_comp_equiv e]
      simp only [hAAB, hqp]
      rfl
    rw [e1, e2, e3]
    ring
  rw [i1, i2, mutualInfo_eq_entropy_add hp]
  linarith

end TwoBlocks

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype Y] [DecidableEq Q] (ch : FiniteStateChannel Q X Y)

/-- The probability that the channel, started in the state `α`, receives the inputs `x` as the
outputs `y` and is then in the state `β`; zero if the lengths differ. -/
noncomputable def outputStateProbFrom (ch : FiniteStateChannel Q X Y) :
    Q → List X → List Y → Q → ℝ
  | α, [], [], β => if α = β then 1 else 0
  | α, i :: x, j :: y, β => ∑ γ, ch.prob α i γ j * ch.outputStateProbFrom γ x y β
  | _, [], _ :: _, _ => 0
  | _, _ :: _, [], _ => 0

theorem outputProbFrom_append {N : ℕ} (α : Q) (x : Fin N → X) (y : Fin N → Y) (x' : List X)
    (y' : List Y) : ch.outputProbFrom α (List.ofFn x ++ x') (List.ofFn y ++ y') =
      ∑ β, ch.outputStateProbFrom α (List.ofFn x) (List.ofFn y) β * ch.outputProbFrom β x' y' := by
  induction N generalizing α with
  | zero => simp [outputStateProbFrom]
  | succ N ih =>
    simp only [List.ofFn_succ, List.cons_append, outputProbFrom, outputStateProbFrom, ih, sum_mul,
      mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem sum_outputStateProbFrom {N : ℕ} (α : Q) (x : Fin N → X) (β : Q) :
    ∑ y : Fin N → Y, ch.outputStateProbFrom α (List.ofFn x) (List.ofFn y) β =
      ch.stateProbFrom α (List.ofFn x) β := by
  induction N generalizing α with
  | zero => simp [outputStateProbFrom, stateProbFrom]
  | succ N ih =>
    rw [sum_block_cons]
    simp only [UnifilarSource.ofFn_block_cons]
    rw [List.ofFn_succ]
    simp only [outputStateProbFrom, stateProbFrom]
    calc ∑ j : Y, ∑ y : Fin N → Y, ∑ γ, ch.prob α (x 0) γ j *
          ch.outputStateProbFrom γ (List.ofFn fun i ↦ x i.succ) (List.ofFn y) β
        = ∑ j : Y, ∑ γ, ch.prob α (x 0) γ j * ∑ y : Fin N → Y,
          ch.outputStateProbFrom γ (List.ofFn fun i ↦ x i.succ) (List.ofFn y) β := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [mul_sum]
      _ = _ := by
          simp_rw [ih, sum_mul]
          rw [Finset.sum_comm]

/-- The law of the inputs and outputs of `n` symbols when the inputs have the law `P` and the
initial state of the channel the law `ρ`. -/
private noncomputable def sentLaw (ρ : Q → ℝ) {n : ℕ} (P : (Fin n → X) → ℝ) :
    (Fin n → X) × (Fin n → Y) → ℝ :=
  fun xy ↦ P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2

omit [DecidableEq Q] in
private theorem sentLaw_isProb [Fintype X] {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {n : ℕ} {P : (Fin n → X) → ℝ} (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) :
    (∀ xy, 0 ≤ ch.sentLaw ρ P xy) ∧ ∑ xy, ch.sentLaw ρ P xy = 1 := by
  refine ⟨fun xy ↦ mul_nonneg (hP.1 _) (sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α)
    (ch.blockProb_nonneg _ _ _)), ?_⟩
  have h : ∀ x : Fin n → X, ∑ y : Fin n → Y, ∑ α, ρ α * ch.blockProb α x y = 1 := fun x ↦ by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, ch.sum_blockProb, mul_one]
    exact hρ.2
  rw [Fintype.sum_prod_type]
  simp only [sentLaw, ← mul_sum, h, mul_one, hP.2]

/-- **Two successive independent blocks.** Let the first `N` inputs have the law `P₁`, and the next
`n` inputs, independent of them, the law `P₂`. If from every initial law of the state of the channel
the last `n` inputs and their outputs have a mutual information at least `d`, the `N + n` inputs and
outputs have a mutual information at least that of the first `N` plus `d`. -/
theorem mutualInfo_append_ge [Fintype X] {N n : ℕ} {P₁ : (Fin N → X) → ℝ}
    (hP₁ : (∀ x, 0 ≤ P₁ x) ∧ ∑ x, P₁ x = 1) {P₂ : (Fin n → X) → ℝ}
    (hP₂ : (∀ x, 0 ≤ P₂ x) ∧ ∑ x, P₂ x = 1) {P : (Fin (N + n) → X) → ℝ}
    (hP : ∀ x₁ x₂, P (Fin.append x₁ x₂) = P₁ x₁ * P₂ x₂) {d : ℝ}
    (hd : ∀ ρ : Q → ℝ, (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1 →
      d ≤ mutualInfo fun xy : (Fin n → X) × (Fin n → Y) ↦
        P₂ xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    mutualInfo (fun xy : (Fin N → X) × (Fin N → Y) ↦
        P₁ xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2) + d ≤
      mutualInfo fun xy : (Fin (N + n) → X) × (Fin (N + n) → Y) ↦
        P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2 := by
  have hP0 : ∀ x, 0 ≤ P x := fun x ↦ by
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (Fin.appendEquiv N n).surjective x
    exact (hP x₁ x₂).symm ▸ mul_nonneg (hP₁.1 _) (hP₂.1 _)
  have hJ0 : ∀ xy : (Fin (N + n) → X) × (Fin (N + n) → Y),
      0 ≤ P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2 := fun xy ↦
    mul_nonneg (hP0 _) (sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.blockProb_nonneg _ _ _))
  have hblock : ∀ (α : Q) (x₁ : Fin N → X) (x₂ : Fin n → X) (y₁ : Fin N → Y) (y₂ : Fin n → Y),
      ch.blockProb α (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
        ∑ β, ch.outputStateProbFrom α (List.ofFn x₁) (List.ofFn y₁) β * ch.blockProb β x₂ y₂ :=
    fun α x₁ x₂ y₁ y₂ ↦ by
      rw [blockProb, List.ofFn_fin_append, List.ofFn_fin_append, outputProbFrom_append]
      rfl
  have hsumy : ∀ (α : Q) (x₁ : Fin N → X) (x₂ : Fin n → X) (y₁ : Fin N → Y),
      ∑ y₂ : Fin n → Y, ch.blockProb α (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
        ch.blockProb α x₁ y₁ := fun α x₁ x₂ y₁ ↦ by
    simp_rw [hblock]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, ch.sum_blockProb]
    have := ch.outputProbFrom_append α x₁ y₁ [] []
    simp only [List.append_nil, outputProbFrom] at this
    exact this.symm
  -- the law of the state of the channel after the first block
  set σ : (Fin N → X) → Q → ℝ := fun x₁ β ↦ ∑ α, ρ α * ch.stateProbFrom α (List.ofFn x₁) β with hσ
  have hσp : ∀ x₁, (∀ β, 0 ≤ σ x₁ β) ∧ ∑ β, σ x₁ β = 1 := fun x₁ ↦ by
    refine ⟨fun β ↦ sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.stateProbFrom_nonneg _ _ _), ?_⟩
    rw [hσ, Finset.sum_comm]
    simp_rw [← mul_sum, ch.sum_stateProbFrom, mul_one]
    exact hρ.2
  have hqp : ∀ (x₁ : Fin N → X) (x₂ : Fin n → X) (y₂ : Fin n → Y), ∑ y₁ : Fin N → Y,
      P (Fin.append x₁ x₂) * ∑ α, ρ α * ch.blockProb α (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
        P₁ x₁ * ch.sentLaw (σ x₁) P₂ (x₂, y₂) := fun x₁ x₂ y₂ ↦ by
    have h : ∑ y₁ : Fin N → Y, ∑ α, ρ α * ch.blockProb α (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
        ∑ β, σ x₁ β * ch.blockProb β x₂ y₂ := by
      calc ∑ y₁ : Fin N → Y, ∑ α, ρ α * ch.blockProb α (Fin.append x₁ x₂) (Fin.append y₁ y₂)
          = ∑ α, ρ α * ∑ β, (∑ y₁ : Fin N → Y, ch.outputStateProbFrom α (List.ofFn x₁)
              (List.ofFn y₁) β) * ch.blockProb β x₂ y₂ := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun α _ ↦ ?_
            rw [← mul_sum]
            simp_rw [hblock, sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ β, σ x₁ β * ch.blockProb β x₂ y₂ := by
            simp only [sum_outputStateProbFrom, hσ, sum_mul, mul_sum]
            rw [Finset.sum_comm]
            exact sum_congr rfl fun β _ ↦ sum_congr rfl fun α _ ↦ by ring
    rw [← mul_sum, h, hP, sentLaw, mul_assoc]
  have key := mutualInfo_add_sum_mutualInfo_le
    (p := fun w : ((Fin N → X) × (Fin n → X)) × ((Fin N → Y) × (Fin n → Y)) ↦
      P (Fin.append w.1.1 w.1.2) *
        ∑ α, ρ α * ch.blockProb α (Fin.append w.1.1 w.1.2) (Fin.append w.2.1 w.2.2))
    (fun w ↦ hJ0 (Fin.append w.1.1 w.1.2, Fin.append w.2.1 w.2.2)) hP₁.1
    (q := fun x₁ ↦ ch.sentLaw (σ x₁) P₂) (fun x₁ ↦ ch.sentLaw_isProb (hσp x₁) hP₂) hqp
  have hL : mutualInfo (fun w : ((Fin N → X) × (Fin n → X)) × ((Fin N → Y) × (Fin n → Y)) ↦
      P (Fin.append w.1.1 w.1.2) *
        ∑ α, ρ α * ch.blockProb α (Fin.append w.1.1 w.1.2) (Fin.append w.2.1 w.2.2)) =
      mutualInfo fun xy : (Fin (N + n) → X) × (Fin (N + n) → Y) ↦
        P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2 := by
    have h := mutualInfo_comp_equiv (Fin.appendEquiv N n) (Fin.appendEquiv N n)
      (q := fun xy : (Fin (N + n) → X) × (Fin (N + n) → Y) ↦
        P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2) hJ0
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk] at h
    exact h
  have h1 : (fun w : (Fin N → X) × (Fin N → Y) ↦ ∑ x₂ : Fin n → X, ∑ y₂ : Fin n → Y,
      P (Fin.append w.1 x₂) *
        ∑ α, ρ α * ch.blockProb α (Fin.append w.1 x₂) (Fin.append w.2 y₂)) =
      fun xy ↦ P₁ xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2 := by
    funext w
    have : ∀ x₂ : Fin n → X, ∑ y₂ : Fin n → Y,
        ∑ α, ρ α * ch.blockProb α (Fin.append w.1 x₂) (Fin.append w.2 y₂) =
          ∑ α, ρ α * ch.blockProb α w.1 w.2 := fun x₂ ↦ by
      rw [Finset.sum_comm]
      simp_rw [← mul_sum, hsumy]
    simp_rw [← mul_sum, this, hP]
    rw [← sum_mul, ← mul_sum, hP₂.2, mul_one]
  rw [hL] at key
  simp only at key
  rw [h1] at key
  refine le_trans (add_le_add le_rfl ?_) key
  calc d = ∑ x₁, P₁ x₁ * d := by rw [← sum_mul, hP₁.2, one_mul]
    _ ≤ _ := sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (hd (σ x₁) (hσp x₁)) (hP₁.1 x₁)

end FiniteStateChannel

namespace UnifilarSource

variable {S S' X : Type*} [Fintype X]

/-- The unifilar source `src` with its states renamed by `e`. -/
def relabel (src : UnifilarSource S X) (e : S ≃ S') : UnifilarSource S' X where
  prob s := src.prob (e.symm s)
  prob_nonneg _ := src.prob_nonneg _
  sum_prob _ := src.sum_prob _
  next s a := e (src.next (e.symm s) a)

/-- Renaming the states does not change the probabilities of the letters. -/
theorem probFrom_relabel (src : UnifilarSource S X) (e : S ≃ S') (s : S) (l : List X) :
    (src.relabel e).probFrom (e s) l = src.probFrom s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [probFrom]
    rw [show (src.relabel e).next (e s) a = e (src.next s a) by simp [relabel], ih]
    simp [relabel]

section IndependentBlocks

variable [DecidableEq X] {m : List X → ℝ}

omit [DecidableEq X] in
private theorem eq_zero_append (hm0 : ∀ l, 0 ≤ m l) (hms : ∀ l, ∑ a, m (l ++ [a]) = m l) {l : List X}
    (h : m l = 0) (a : X) : m (l ++ [a]) = 0 := by
  have := hms l
  rw [h] at this
  exact (sum_eq_zero_iff_of_nonneg fun a _ ↦ hm0 _).1 this a (mem_univ a)

/-- **The source of independent blocks** of `N` letters: `m l` is the probability that a block begins
with the letters `l`. The state is the sequence `l` of the letters of the present block already
produced; the letter `a` has then the probability `m (l a) / m l` (in the states of probability
zero, the letter is `x₀`). -/
noncomputable def independentBlocks (m : List X → ℝ) (hm0 : ∀ l, 0 ≤ m l)
    (hms : ∀ l, ∑ a, m (l ++ [a]) = m l) (x₀ : X) {N : ℕ} (hN : 0 < N) :
    UnifilarSource {l : List X // l.length < N} X where
  prob l a := if m l = 0 then (if a = x₀ then 1 else 0) else m (l ++ [a]) / m l
  prob_nonneg l a := by
    split_ifs
    exacts [zero_le_one, le_rfl, div_nonneg (hm0 _) (hm0 _)]
  sum_prob l := by
    split_ifs with h
    · simp
    · rw [← sum_div, hms, div_self h]
  next l a := if h : ((l : List X) ++ [a]).length < N then ⟨l ++ [a], h⟩ else ⟨[], hN⟩

variable (hm0 : ∀ l, 0 ≤ m l) (hms : ∀ l, ∑ a, m (l ++ [a]) = m l) (x₀ : X) {N : ℕ} (hN : 0 < N)

private theorem mul_probFrom_independentBlocks (u : List X) : ∀ (l : {l : List X // l.length < N})
    (r : List X), u ≠ [] → (l : List X).length + u.length = N →
      m l * (independentBlocks m hm0 hms x₀ hN).probFrom l (u ++ r) =
        m (l ++ u) * (independentBlocks m hm0 hms x₀ hN).probFrom ⟨[], hN⟩ r := by
  induction u with
  | nil => intro l r h; exact absurd rfl h
  | cons a u ih =>
    intro l r _ hlen
    have hstep : m l * (independentBlocks m hm0 hms x₀ hN).prob l a = m (l ++ [a]) := by
      simp only [independentBlocks]
      split_ifs with h h'
      · rw [h, eq_zero_append hm0 hms h, zero_mul]
      · rw [h, eq_zero_append hm0 hms h, zero_mul]
      · rw [mul_div_cancel₀ _ h]
    rw [List.cons_append, probFrom, ← mul_assoc, hstep]
    rcases eq_or_ne u [] with rfl | hu
    · have hn : (independentBlocks m hm0 hms x₀ hN).next l a = ⟨[], hN⟩ := by
        simp only [List.length_cons, List.length_nil, zero_add] at hlen
        simp only [independentBlocks]
        rw [dite_eq_right (by simp [hlen])]
      rw [hn, List.nil_append]
    · have hul : 0 < u.length := List.length_pos_of_ne_nil hu
      have hlt : ((l : List X) ++ [a]).length < N := by
        simp only [List.length_cons] at hlen
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hn : (independentBlocks m hm0 hms x₀ hN).next l a = ⟨l ++ [a], hlt⟩ := by
        simp only [independentBlocks]
        rw [dite_eq_left hlt]
      rw [hn]
      have := ih ⟨l ++ [a], hlt⟩ r hu (by
        simp only [List.length_cons] at hlen
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
      simp only at this
      rw [this, List.append_assoc]
      rfl

/-- **The blocks are independent**: at the start of a block, the probability of a whole block `u`
followed by the letters `r` is `m u` times the probability of `r` at the start of a block. -/
theorem probFrom_independentBlocks (hm1 : m [] = 1) {u : List X} (hu : u.length = N) (r : List X) :
    (independentBlocks m hm0 hms x₀ hN).probFrom ⟨[], hN⟩ (u ++ r) =
      m u * (independentBlocks m hm0 hms x₀ hN).probFrom ⟨[], hN⟩ r := by
  have h := mul_probFrom_independentBlocks hm0 hms x₀ hN u ⟨[], hN⟩ r
    (List.length_pos_iff.1 (hu ▸ hN)) (by simpa using hu)
  simpa [hm1] using h

/-- Every state of the source of independent blocks, its states renamed, leads to the start of a
block. -/
theorem exists_pow_pos_independentBlocks [Fintype S'] [DecidableEq S']
    (e : {l : List X // l.length < N} ≃ S') (s : S') :
    ∃ k, 0 < (((independentBlocks m hm0 hms x₀ hN).relabel e).stateMatrix ^ k) s
      (e ⟨[], hN⟩) := by
  set src := (independentBlocks m hm0 hms x₀ hN).relabel e with hsrc
  suffices h : ∀ (j : ℕ) (l : {l : List X // l.length < N}), N - (l : List X).length ≤ j →
      ∃ k, 0 < (src.stateMatrix ^ k) (e l) (e ⟨[], hN⟩) by
    obtain ⟨l, rfl⟩ := e.surjective s
    exact h _ l le_rfl
  intro j
  induction j with
  | zero => intro l hl; exact absurd l.2 (by omega)
  | succ j ih =>
    intro l hl
    obtain ⟨a, -, ha⟩ : ∃ a ∈ univ, 0 < src.prob (e l) a :=
      exists_lt_of_sum_lt (by simp [src.sum_prob])
    have hpos := src.stateMatrix_next_pos ha
    have hnext : src.next (e l) a = e ((independentBlocks m hm0 hms x₀ hN).next l a) := by
      simp [hsrc, relabel]
    rw [hnext] at hpos
    by_cases hlt : ((l : List X) ++ [a]).length < N
    · have hn : (independentBlocks m hm0 hms x₀ hN).next l a = ⟨l ++ [a], hlt⟩ := by
        simp only [independentBlocks]
        rw [dite_eq_left hlt]
      rw [hn] at hpos
      obtain ⟨k, hk⟩ := ih ⟨l ++ [a], hlt⟩ (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hpos hk) (single_le_sum
        (f := fun u ↦ src.stateMatrix (e l) u * (src.stateMatrix ^ k) u (e ⟨[], hN⟩))
        (fun u _ ↦ mul_nonneg (src.stateMatrix_nonneg _ _)
          (Matrix.nonneg_of_mem_rowStochastic (pow_mem src.stateMatrix_mem_rowStochastic k)))
        (mem_univ _))
    · have hn : (independentBlocks m hm0 hms x₀ hN).next l a = ⟨[], hN⟩ := by
        simp only [independentBlocks]
        rw [dite_eq_right hlt]
      rw [hn] at hpos
      exact ⟨1, by rwa [pow_one]⟩

end IndependentBlocks

end UnifilarSource

namespace FiniteStateChannel

variable {S Q X Y : Type*} [Fintype S] [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq S]
  [DecidableEq Q]

/-- **Independent blocks reach every rate of an indecomposable channel.** Let the hidden Markov
source `K`, with the law `μ` of its state, feed an indecomposable channel, whose initial state has
the law `ρ`, with a mutual information of the first `N` inputs and outputs at least `R N` for
infinitely many `N`. For every `δ > 0` there are a unifilar source, a state `s₀` of it to which
every state leads, and `N > 0` such that, from `s₀` and from every initial law of the state of the
channel, the first `b N` inputs and outputs have a mutual information at least `b N (R - δ)`, for
every `b`. The source produces independent blocks of `N` letters with the law of the first `N`
letters of `K`. -/
theorem IsIndecomposable.exists_independentBlocks_ge {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) (K : HMMKernel S X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {R : ℝ}
    (hR : ∃ᶠ N : ℕ in atTop,
      R ≤ mutualInfo ((ch.feedKernel K).pairLaw (fun z ↦ μ z.1 * ρ z.2) N) / N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (s₀ : Fin n) (N : ℕ),
      (∀ s, ∃ k, 0 < (src.stateMatrix ^ k) s s₀) ∧ 0 < N ∧
        ∀ ρ' : Q → ℝ, (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 → ∀ b : ℕ,
          b * (N * (R - δ)) ≤ mutualInfo fun xy : (Fin (b * N) → X) × (Fin (b * N) → Y) ↦
            src.probFrom s₀ (List.ofFn xy.1) * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 := by
  classical
  -- the probability that `K` produces first the letters `l`
  set m : List X → ℝ := fun l ↦ ∑ s, μ s * K.emitFrom s l with hm
  have hm0 : ∀ l, 0 ≤ m l := fun l ↦
    sum_nonneg fun s _ ↦ mul_nonneg (hμ.1 s) (K.emitFrom_nonneg _ _)
  have hm1 : m [] = 1 := by simp [hm, HMMKernel.emitFrom, hμ.2]
  have hms : ∀ l, ∑ a, m (l ++ [a]) = m l := fun l ↦ by
    simp only [hm]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, K.sum_emitFrom_append]
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hms []
    rw [hm1] at this
    simp at this
  -- a length `N` for which the initial state of the channel has little effect
  obtain ⟨N₀, hN₀⟩ := hch.exists_abs_mutualInfo_sub_le K hδ
  obtain ⟨N, hNR, hN⟩ := (hR.and_eventually (eventually_ge_atTop (max N₀ 1))).exists
  have hN1 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [le_div_iff₀ hNr] at hNR
  have hpair : ∀ ρ' : Q → ℝ, (ch.feedKernel K).pairLaw (fun z ↦ μ z.1 * ρ' z.2) N =
      fun xy ↦ m (List.ofFn xy.1) * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 := fun ρ' ↦ by
    funext xy
    simp only [HMMKernel.pairLaw, HMMKernel.law, feedKernel_emitFrom, Fintype.sum_prod_type, hm,
      sum_mul_sum]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun α _ ↦ by ring
  have hprod : ∀ ρ' : Q → ℝ, (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
      (∀ z : S × Q, 0 ≤ μ z.1 * ρ' z.2) ∧ ∑ z : S × Q, μ z.1 * ρ' z.2 = 1 := fun ρ' hρ' ↦
    ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ'.1 _), by
      simp [Fintype.sum_prod_type, ← mul_sum, hρ'.2, hμ.2]⟩
  have hone : ∀ ρ' : Q → ℝ, (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
      N * (R - δ) ≤ mutualInfo fun xy : (Fin N → X) × (Fin N → Y) ↦
        m (List.ofFn xy.1) * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 := fun ρ' hρ' ↦ by
    have h := hN₀ N ((le_max_left _ _).trans hN) _ _ (hprod ρ hρ) (hprod ρ' hρ') fun s ↦ by
      simp [← mul_sum, hρ.2, hρ'.2]
    rw [← hpair, abs_le] at *
    nlinarith [h.1, h.2]
  -- the source of independent blocks
  have : Finite {l : List X // l.length < N} := (List.finite_length_lt X N).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {l : List X // l.length < N}
  set src := (UnifilarSource.independentBlocks m hm0 hms x₀ hN1).relabel e with hsrc
  refine ⟨n, src, e ⟨[], hN1⟩, N,
    UnifilarSource.exists_pow_pos_independentBlocks hm0 hms x₀ hN1 e, hN1, fun ρ' hρ' b ↦ ?_⟩
  have hblock : ∀ (u : Fin N → X) (r : List X), src.probFrom (e ⟨[], hN1⟩) (List.ofFn u ++ r) =
      m (List.ofFn u) * src.probFrom (e ⟨[], hN1⟩) r := fun u r ↦ by
    rw [hsrc, UnifilarSource.probFrom_relabel, UnifilarSource.probFrom_relabel,
      UnifilarSource.probFrom_independentBlocks hm0 hms x₀ hN1 hm1 (List.length_ofFn)]
  set F : (Q → ℝ) → ℕ → ℝ := fun ρ' n ↦ mutualInfo fun xy : (Fin n → X) × (Fin n → Y) ↦
    src.probFrom (e ⟨[], hN1⟩) (List.ofFn xy.1) * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 with hF
  suffices h : ∀ (b : ℕ) (ρ' : Q → ℝ), (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
      b * (N * (R - δ)) ≤ F ρ' (b * N) from h b ρ' hρ'
  intro b
  induction b with
  | zero =>
    intro ρ' hρ'
    have h0 : ∀ xy : (Fin (0 * N) → X) × (Fin (0 * N) → Y), 0 ≤
        src.probFrom (e ⟨[], hN1⟩) (List.ofFn xy.1) * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 :=
      fun xy ↦ mul_nonneg (src.probFrom_nonneg _ _)
        (sum_nonneg fun α _ ↦ mul_nonneg (hρ'.1 α) (ch.blockProb_nonneg _ _ _))
    simp only [Nat.cast_zero, zero_mul]
    exact mutualInfo_nonneg (ch.sentLaw_isProb hρ' ⟨fun x ↦ src.probFrom_nonneg _ _,
      src.sum_probFrom _ _⟩)
  | succ b ih =>
    intro ρ' hρ'
    have hlen : (b + 1) * N = N + b * N := by ring
    rw [hlen]
    have hK := K.law_isProb hμ N
    have h := ch.mutualInfo_append_ge (N := N) (n := b * N) (P₁ := fun x ↦ m (List.ofFn x))
      ⟨fun x ↦ hm0 _, hK.2⟩
      (P₂ := fun x ↦ src.probFrom (e ⟨[], hN1⟩) (List.ofFn x))
      ⟨fun x ↦ src.probFrom_nonneg _ _, src.sum_probFrom _ _⟩
      (P := fun x ↦ src.probFrom (e ⟨[], hN1⟩) (List.ofFn x))
      (fun x₁ x₂ ↦ by rw [List.ofFn_fin_append, hblock]) (fun ρ'' hρ'' ↦ ih ρ'' hρ'') hρ'
    have h1 := hone ρ' hρ'
    push_cast
    refine le_trans ?_ h
    linarith

end FiniteStateChannel

end InformationTheory
