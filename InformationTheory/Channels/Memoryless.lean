module

public import InformationTheory.Channels.MemorylessRandomCode
public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Sources.TypicalSet
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Memoryless channels

A memoryless channel is given by the probabilities `p_i(j)` that the input `i` is received as the
output `j`. With the law `P` of a single input, the input and the output have the joint law
`Pᵢ pᵢ(j)` (`jointOf P`), the output has the law `qⱼ = ∑ᵢ Pᵢ pᵢ(j)` (`outputLaw P`), and the rate of
transmission is the mutual information `I(P) = H(x) - H_y(x)` (`mutualInfoOf P`). The capacity of
the channel, the least upper bound of the rates of transmission of all sources
(`FiniteStateChannel.IsCapacityFromAll`), is the largest value of `I(P)` (Shannon 1948; Cover and
Thomas, *Elements of Information Theory*, 2nd ed., Section 7.9, for the bound `I(Xⁿ; Yⁿ) ≤ n C`).

A positive law of largest `I(P)` satisfies the equations that the method of Lagrange gives for the
condition `∑ᵢ Pᵢ = 1`, `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) = μ` for every `s`, and `μ` is then the capacity
(Shannon 1948). In general the laws `P` of largest `I(P)` are characterized by the conditions of
Kuhn and Tucker:
`∑ⱼ pₛ(j) log (pₛ(j) / qⱼ)` equals the capacity when `Pₛ > 0` and is at most the capacity when
`Pₛ = 0` (Gallager, *Information Theory and Reliable Communication*, 1968, Theorem 4.5.1). When
the matrix `p` is square and invertible and all `Pₛ > 0`, these equations can be solved for `P`
(Shannon 1948): with `h` the matrix such that `∑ₛ hₛₜ pₛⱼ = δₜⱼ`,
`Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)`.

A channel whose rows are rearrangements of one another, and whose columns are rearrangements of one
another, has capacity `log m - H(p_{i₀})`, `m` the number of outputs. A channel whose inputs and
outputs fall into groups such that no input of one group is received as an output of another has
capacity `log ∑ₙ e^{Cₙ}`, `Cₙ` the capacity of the `n`-th group, used with total probability
`e^{Cₙ} / ∑ₘ e^{Cₘ}` (Shannon 1948).

A set `S` of input blocks of length `n`, used with equal probabilities, is decoded by maximum
likelihood: the receiver selects, from the received block, the most probable cause in `S`. The
largest number of blocks for which the probability of an incorrect decoding is at most `q`,
`N(n, q)`, satisfies `log N(n, q) / n → C` for `0 < q < 1`: the coding theorem and the strong
converse (Shannon 1948; Wolfowitz 1957). The converse is proved by a bound of the form
`1 - K / (n (R - C)²) - e^{-n (R - C) / 2}` for the probability of error at the rate `R > C`,
averaged over the blocks of `S`, which is the form that Gallager (1968, Theorem 5.8.5) gives to
Wolfowitz's converse; Arimoto (1973) has an exponential bound of the probability of a correct
decoding. Random codes whose codewords have independent letters with a law of largest `I(P)` are
almost all good: below capacity, the probability that such a code has a probability of error above
`δ` tends to zero.

## Main definitions

* `MemorylessChannel.binarySymmetric p`: the binary symmetric channel.
* `MemorylessChannel.jointOf`, `MemorylessChannel.outputLaw`, `MemorylessChannel.mutualInfoOf`
* `MemorylessChannel.inputRates`: the values of `I(P)` over the laws `P` of the input.
* `MemorylessChannel.blockChannel ch n`: the channel on blocks of `n` symbols.
* `MemorylessChannel.IsMLDecoder`, `MemorylessChannel.decodingErrorProb`,
  `MemorylessChannel.maxReliableSignals` (`N(n, q)`)
* `MemorylessChannel.codebookErrorProb`, `MemorylessChannel.randomCodebookProb`

## Main results

* `MemorylessChannel.isCapacityFromAll_iff_isGreatest`,
  `MemorylessChannel.isCapacityFrom_iff_isGreatest`: the capacity is the largest `I(P)`.
* `MemorylessChannel.exists_isGreatest_inputRates`
* `MemorylessChannel.mutualInfoOf_eq`: `I(P) = ∑ Pᵢ pᵢⱼ log pᵢⱼ - ∑ Pᵢ pᵢⱼ log qⱼ`.
* `MemorylessChannel.exists_multiplier_of_isGreatest`,
  `MemorylessChannel.mutualInfoOf_eq_of_forall_sum_eq`: the equations of Lagrange.
* `MemorylessChannel.isGreatest_iff_kkt`: the conditions of Kuhn and Tucker.
* `MemorylessChannel.isGreatest_blockChannel`: blocks of independent inputs attain `n C`.
* `MemorylessChannel.isGreatest_of_eq_inverse_formula`,
  `MemorylessChannel.eq_inverse_formula_of_isGreatest`: the solution with the inverse matrix.
* `MemorylessChannel.isGreatest_of_symmetric`
* `MemorylessChannel.isGreatest_of_groups`
* `MemorylessChannel.tendsto_log_maxReliableSignals`
* `MemorylessChannel.tendsto_randomCodebook_errorProb`
-/

@[expose] public section

open Filter Topology Finset Real

namespace InformationTheory

namespace MemorylessChannel

/-- The binary symmetric channel: each binary digit is received wrongly with probability `p`. -/
noncomputable def binarySymmetric (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    MemorylessChannel Bool Bool where
  prob i j := if i = j then 1 - p else p
  prob_nonneg i j := by split_ifs <;> linarith
  sum_prob i := by cases i <;> simp

variable {X Y : Type*} [Fintype X] [Fintype Y] (ch : MemorylessChannel X Y)

/-- The joint law `Pᵢ pᵢ(j)` of the input and the output, the input having the law `P`. -/
def jointOf (P : X → ℝ) : X × Y → ℝ :=
  fun ij ↦ P ij.1 * ch.prob ij.1 ij.2

/-- The law `qⱼ = ∑ᵢ Pᵢ pᵢ(j)` of the output, the input having the law `P`. -/
def outputLaw (P : X → ℝ) : Y → ℝ :=
  fun j ↦ ∑ i, P i * ch.prob i j

/-- The rate of transmission `H(x) - H_y(x)` of a single symbol whose input has the law `P`. -/
noncomputable def mutualInfoOf (P : X → ℝ) : ℝ :=
  mutualInfo (ch.jointOf P)

/-- The values of `I(P)` over the laws `P` of the input. -/
def inputRates : Set ℝ :=
  {r | ∃ P : X → ℝ, (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧ r = ch.mutualInfoOf P}

omit [Fintype X] in
private theorem jointOf_nonneg {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) (ij : X × Y) :
    0 ≤ ch.jointOf P ij :=
  mul_nonneg (hP _) (ch.prob_nonneg _ _)

omit [Fintype X] in
private theorem marginalFst_jointOf (P : X → ℝ) : marginalFst (ch.jointOf P) = P := by
  funext i
  simp [marginalFst, jointOf, ← mul_sum, ch.sum_prob]

private theorem outputLaw_isProb {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    (∀ j, 0 ≤ ch.outputLaw P j) ∧ ∑ j, ch.outputLaw P j = 1 := by
  refine ⟨fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (hP.1 i) (ch.prob_nonneg i j), ?_⟩
  simp only [outputLaw]
  rw [sum_comm]
  simp [← mul_sum, ch.sum_prob, hP.2]

private theorem condEntropy_jointOf (P : X → ℝ) :
    condEntropy (ch.jointOf P) = -∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) := by
  rw [condEntropy, marginalFst_jointOf, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h : P i = 0
  · simp [jointOf, h]
  · simp [jointOf, mul_div_cancel_left₀ _ h]

/-- `H(x) - H_y(x) = H(y) - H_x(y)`. -/
private theorem mutualInfoOf_eq_sub {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ch.mutualInfoOf P = entropy (ch.outputLaw P) - condEntropy (ch.jointOf P) := by
  have h : marginalSnd (ch.jointOf P) = ch.outputLaw P := rfl
  have h' : condEntropy (swapDist (ch.jointOf P)) =
      entropy (ch.jointOf P) - entropy (ch.outputLaw P) := by
    rw [condEntropy_eq_entropy_sub (p := swapDist (ch.jointOf P))
      fun ba ↦ ch.jointOf_nonneg hP ba.swap, entropy_swapDist, marginalFst_swapDist, h]
  rw [mutualInfoOf, mutualInfo, condEntropy_eq_entropy_sub (ch.jointOf_nonneg hP), h']
  ring

/-- `I(P) = ∑ᵢⱼ Pᵢ pᵢⱼ log pᵢⱼ - ∑ⱼ qⱼ log qⱼ`. -/
private theorem mutualInfoOf_eq_add {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ch.mutualInfoOf P = ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) +
      ∑ j, negMulLog (ch.outputLaw P j) := by
  rw [mutualInfoOf_eq_sub ch hP, condEntropy_jointOf, entropy]
  ring

private theorem sum_mul_log_outputLaw (P : X → ℝ) (q : Y → ℝ) :
    ∑ i, ∑ j, P i * ch.prob i j * log (q j) = ∑ j, ch.outputLaw P j * log (q j) := by
  rw [sum_comm]
  simp [outputLaw, sum_mul]

/-- `I(P)` has a largest value. -/
theorem exists_isGreatest_inputRates [Nonempty X] : ∃ C, IsGreatest ch.inputRates C := by
  classical
  let f : (X → ℝ) → ℝ := fun P ↦ ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) +
    ∑ j, negMulLog (ch.outputLaw P j)
  have hf : Continuous f := by
    refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ ↦
      continuous_negMulLog.comp ?_)
    unfold outputLaw
    fun_prop
  let Δ : Set (X → ℝ) := {P | (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1}
  have hne : Δ.Nonempty := ⟨fun i ↦ if i = Classical.arbitrary X then 1 else 0,
    fun i ↦ by dsimp only; split_ifs <;> simp, by simp⟩
  have hclosed : IsClosed Δ := by
    have h1 : IsClosed {P : X → ℝ | ∀ i, 0 ≤ P i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq (f := fun P : X → ℝ ↦ ∑ i, P i) (by fun_prop) continuous_const)
  have hcomp : IsCompact Δ := (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun P hP ↦ ⟨hP.1, fun i ↦
      (single_le_sum (fun i _ ↦ hP.1 i) (mem_univ i)).trans_eq hP.2⟩
  obtain ⟨P, hP, hmax⟩ := hcomp.exists_isMaxOn hne hf.continuousOn
  refine ⟨f P, ⟨P, hP.1, hP.2, (ch.mutualInfoOf_eq_add hP.1).symm⟩, ?_⟩
  rintro r ⟨P', h₀, h₁, rfl⟩
  rw [ch.mutualInfoOf_eq_add h₀]
  exact hmax ⟨h₀, h₁⟩

/-- `I(P) = ∑ᵢⱼ Pᵢ pᵢⱼ log pᵢⱼ - ∑ᵢⱼ Pᵢ pᵢⱼ log ∑ₖ Pₖ pₖⱼ = H(y) - H_x(y)` for a law `P`. -/
theorem mutualInfoOf_eq {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    ch.mutualInfoOf P =
      ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) -
        ∑ i, ∑ j, P i * ch.prob i j * log (ch.outputLaw P j) := by
  rw [mutualInfoOf_eq_add ch hP.1, sum_mul_log_outputLaw]
  simp only [negMulLog, neg_mul, sum_neg_distrib]
  ring

/-- `∑ᵢ Pᵢ ∑ⱼ pᵢⱼ log (pᵢⱼ / qⱼ) = ∑ᵢⱼ Pᵢ pᵢⱼ log pᵢⱼ - ∑ᵢⱼ Pᵢ pᵢⱼ log qⱼ`, when `q` is positive
at the outputs of the inputs used. -/
private theorem sum_mul_sum_log_div {P : X → ℝ} {q : Y → ℝ}
    (hq : ∀ i j, P i ≠ 0 → 0 < ch.prob i j → 0 < q j) :
    ∑ i, P i * ∑ j, ch.prob i j * log (ch.prob i j / q j) =
      ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) -
        ∑ i, ∑ j, P i * ch.prob i j * log (q j) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hi : P i = 0
  · simp [hi]
  rcases (ch.prob_nonneg i j).eq_or_lt with hj | hj
  · simp [← hj]
  · rw [log_div hj.ne' (hq i j hi hj).ne']
    ring

private theorem outputLaw_pos {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) {i : X} {j : Y}
    (hi : P i ≠ 0) (hj : 0 < ch.prob i j) : 0 < ch.outputLaw P j :=
  sum_pos' (fun i _ ↦ mul_nonneg (hP i) (ch.prob_nonneg i j))
    ⟨i, mem_univ i, mul_pos ((hP i).lt_of_ne' hi) hj⟩

/-- `I(P) = ∑ₛ Pₛ ∑ⱼ pₛⱼ log (pₛⱼ / qⱼ)`, `q` the law of the output. -/
private theorem mutualInfoOf_eq_sum {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    ch.mutualInfoOf P =
      ∑ s, P s * ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) := by
  rw [ch.mutualInfoOf_eq hP, sum_mul_sum_log_div ch fun i j ↦ ch.outputLaw_pos hP.1]

/-- By Gibbs' inequality, `I(P) ≤ ∑ₛ Pₛ ∑ⱼ pₛⱼ log (pₛⱼ / qⱼ)` for every law `q` of the outputs that
is positive at the outputs of the inputs used. -/
private theorem mutualInfoOf_le_sum {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {q : Y → ℝ}
    (hq : (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1) (hPq : ∀ i j, P i ≠ 0 → 0 < ch.prob i j → 0 < q j) :
    ch.mutualInfoOf P ≤ ∑ s, P s * ∑ j, ch.prob s j * log (ch.prob s j / q j) := by
  have hG := (entropy_le_neg_sum_mul_log (ch.outputLaw_isProb hP) hq fun j hj ↦
    sum_eq_zero fun i _ ↦ by
      by_contra hne
      have h := mul_ne_zero_iff.1 hne
      exact (hPq i j h.1 ((ch.prob_nonneg i j).lt_of_ne' h.2)).ne' hj).1
  rw [sum_mul_sum_log_div ch hPq, sum_mul_log_outputLaw, ch.mutualInfoOf_eq_add hP.1]
  rw [entropy] at hG
  linarith

/-- **The equations of Lagrange** (Shannon 1948). A positive law `P` that attains the largest value
of `I` satisfies `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) = μ` for one number `μ` and every input `s`. By the
method of Lagrange, with a multiplier for `∑ᵢ Pᵢ = 1`: the derivative of `I` with respect to `Pₛ` is
`∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) - 1`. The largest value is a local maximum under this condition alone,
since the laws near `P` are positive. -/
theorem exists_multiplier_of_isGreatest {P : X → ℝ} (hP : (∀ i, 0 < P i) ∧ ∑ i, P i = 1) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) :
    ∃ μ : ℝ, ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = μ := by
  classical
  have hP₀ : ∀ i, 0 ≤ P i := fun i ↦ (hP.1 i).le
  let pr : X → StrongDual ℝ (X → ℝ) := fun i ↦ ContinuousLinearMap.proj i
  let φ : (X → ℝ) → ℝ := fun P ↦ ∑ i, P i * ∑ j, ch.prob i j * log (ch.prob i j) +
    ∑ j, negMulLog (ch.outputLaw P j)
  have hφ : ∀ P', (∀ i, 0 ≤ P' i) → φ P' = ch.mutualInfoOf P' := fun P' h ↦ by
    rw [ch.mutualInfoOf_eq_add h]
    simp only [φ, mul_sum, mul_assoc]
  -- the derivative of the rate
  have hout : ∀ j, HasStrictFDerivAt (fun P' : X → ℝ ↦ ch.outputLaw P' j)
      (∑ i, ch.prob i j • pr i) P := fun j ↦
    HasStrictFDerivAt.fun_sum fun i _ ↦ (pr i).hasStrictFDerivAt.mul_const (ch.prob i j)
  have hneg : ∀ j, HasStrictFDerivAt (fun P' : X → ℝ ↦ negMulLog (ch.outputLaw P' j))
      ((-(log (ch.outputLaw P j) + 1)) • ∑ i, ch.prob i j • pr i) P := fun j ↦ by
    by_cases hj : ∀ i, ch.prob i j = 0
    · have h1 : (fun P' : X → ℝ ↦ negMulLog (ch.outputLaw P' j)) = fun _ ↦ 0 := by
        funext P'
        simp [outputLaw, hj]
      rw [h1]
      simpa [hj] using hasStrictFDerivAt_const (0 : ℝ) P
    · push Not at hj
      obtain ⟨i, hi⟩ := hj
      have hq : ch.outputLaw P j ≠ 0 :=
        (ch.outputLaw_pos hP₀ (hP.1 i).ne' ((ch.prob_nonneg i j).lt_of_ne' hi)).ne'
      have h1 : HasStrictDerivAt negMulLog (-(log (ch.outputLaw P j) + 1)) (ch.outputLaw P j) := by
        have h2 := ((hasStrictDerivAt_id (ch.outputLaw P j)).mul (hasStrictDerivAt_log hq)).neg
        have h3 : -(1 * log (ch.outputLaw P j) + id (ch.outputLaw P j) * (ch.outputLaw P j)⁻¹) =
            -(log (ch.outputLaw P j) + 1) := by
          rw [one_mul, id, mul_inv_cancel₀ hq]
        rw [h3] at h2
        refine h2.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
        simp [negMulLog]
      exact h1.comp_hasStrictFDerivAt P (hout j)
  have hderiv : HasStrictFDerivAt φ (∑ i, (∑ j, ch.prob i j * log (ch.prob i j)) • pr i +
      ∑ j, (-(log (ch.outputLaw P j) + 1)) • ∑ i, ch.prob i j • pr i) P :=
    (HasStrictFDerivAt.fun_sum fun i _ ↦ (pr i).hasStrictFDerivAt.mul_const _).add
      (HasStrictFDerivAt.fun_sum fun j _ ↦ hneg j)
  have hsum : HasStrictFDerivAt (fun P' : X → ℝ ↦ ∑ i, P' i) (∑ i, pr i) P :=
    HasStrictFDerivAt.fun_sum fun i _ ↦ (pr i).hasStrictFDerivAt
  have hmax : IsLocalExtrOn φ {P' : X → ℝ | ∑ i, P' i = ∑ i, P i} P := by
    refine .inr ?_
    have hpos : ∀ᶠ P' : X → ℝ in 𝓝 P, ∀ i, 0 < P' i :=
      eventually_all.2 fun i ↦ (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hP.1 i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hpos, self_mem_nhdsWithin] with P' h₀ h₁
    have h₀' : ∀ i, 0 ≤ P' i := fun i ↦ (h₀ i).le
    rw [hφ P' h₀', hφ P hP₀, hPC]
    exact hC.2 ⟨P', h₀', Eq.trans h₁ hP.2, rfl⟩
  obtain ⟨a, b, hab, h⟩ := hmax.exists_multipliers_of_hasStrictFDerivAt_1d hsum hderiv
  have hlin : ∀ s, a + b * (∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) - 1) = 0 :=
    fun s ↦ by
      have h1 := congrArg (fun L : StrongDual ℝ (X → ℝ) ↦ L (Pi.single s 1)) h
      have h2 : ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) =
          ∑ j, ch.prob s j * log (ch.prob s j) - ∑ j, ch.prob s j * log (ch.outputLaw P j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : ch.prob s j = 0
        · simp [hj]
        · rw [log_div hj (ch.outputLaw_pos hP₀ (hP.1 s).ne'
            ((ch.prob_nonneg s j).lt_of_ne' hj)).ne', mul_sub]
      have h3 : ∑ j, (-(log (ch.outputLaw P j) + 1)) * ch.prob s j =
          -∑ j, ch.prob s j * log (ch.outputLaw P j) - 1 := by
        simp only [neg_mul, add_mul, one_mul, sum_neg_distrib, sum_add_distrib, ch.sum_prob,
          mul_comm (log _)]
        ring
      simp only [pr, add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, h3,
        zero_apply] at h1
      rw [h2]
      linarith
  have hb : b ≠ 0 := by
    rintro rfl
    have : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      simpa using hP.2
    have ha := hlin (Classical.arbitrary X)
    exact hab (by simpa using ha)
  refine ⟨1 - a / b, fun s ↦ ?_⟩
  have h1 := hlin s
  field_simp
  linarith

/-- Multiplying the equations of Lagrange by `Pₛ` and summing on `s` shows that the multiplier is
the rate: if `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) = μ` for every `s`, then `I(P) = μ` (Shannon 1948). -/
theorem mutualInfoOf_eq_of_forall_sum_eq {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {μ : ℝ}
    (h : ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = μ) :
    ch.mutualInfoOf P = μ := by
  rw [ch.mutualInfoOf_eq_sum hP]
  simp only [h]
  rw [← sum_mul, hP.2, one_mul]

/-- Let `P` have the largest value `C` of `I`. For `0 < t < 1`, the law `q` of the output for the
input law `(1 - t) P + t δₛ` satisfies `∑ⱼ pₛⱼ log (pₛⱼ / qⱼ) ≤ C`. -/
private theorem sum_log_div_mix_le {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) (s : X) {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t < 1) :
    ∑ j, ch.prob s j * log (ch.prob s j / ((1 - t) * ch.outputLaw P j + t * ch.prob s j)) ≤ C := by
  classical
  set P' : X → ℝ := fun i ↦ (1 - t) * P i + t * if i = s then 1 else 0 with hP'def
  have h1t : 0 < 1 - t := by linarith
  have hP' : (∀ i, 0 ≤ P' i) ∧ ∑ i, P' i = 1 := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg h1t.le (hP.1 i))
      (mul_nonneg ht₀.le (by split_ifs <;> simp)), ?_⟩
    simp [hP'def, sum_add_distrib, ← mul_sum, hP.2]
  have hout : ∀ j, ch.outputLaw P' j = (1 - t) * ch.outputLaw P j + t * ch.prob s j := fun j ↦ by
    simp [outputLaw, hP'def, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have h1 := ch.mutualInfoOf_eq_sum hP'
  have h2 := ch.mutualInfoOf_le_sum hP (ch.outputLaw_isProb hP') fun i j hi hj ↦
    ch.outputLaw_pos hP'.1 (i := i) (by
      have h3 : 0 < (1 - t) * P i := mul_pos h1t ((hP.1 i).lt_of_ne' hi)
      have h4 : 0 ≤ t * if i = s then (1 : ℝ) else 0 := mul_nonneg ht₀.le (by split_ifs <;> simp)
      exact (add_pos_of_pos_of_nonneg h3 h4).ne') hj
  have h3 : ch.mutualInfoOf P' ≤ C := hC.2 ⟨P', hP'.1, hP'.2, rfl⟩
  simp only [hout] at h1 h2
  set D : X → ℝ := fun i ↦ ∑ j, ch.prob i j *
    log (ch.prob i j / ((1 - t) * ch.outputLaw P j + t * ch.prob s j)) with hD
  have h4 : ∑ i, P' i * D i = (1 - t) * ∑ i, P i * D i + t * D s := by
    simp [hP'def, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  change _ = ∑ i, P' i * D i at h1
  change _ ≤ ∑ i, P i * D i at h2
  change D s ≤ C
  rw [hPC] at h2
  have h5 := mul_le_mul_of_nonneg_left h2 h1t.le
  refine le_of_mul_le_mul_left ?_ ht₀
  linarith

private theorem outputLaw_pos_of_isGreatest {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1)
    {C : ℝ} (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) (s : X) {j₀ : Y}
    (hj₀ : 0 < ch.prob s j₀) : 0 < ch.outputLaw P j₀ := by
  classical
  have hq := ch.outputLaw_isProb hP
  refine (hq.1 j₀).lt_of_ne' fun h0 ↦ ?_
  have hle1 : ∀ j, ch.outputLaw P j ≤ 1 := fun j ↦
    hq.2 ▸ single_le_sum (fun j _ ↦ hq.1 j) (mem_univ j)
  have hple1 : ∀ j, ch.prob s j ≤ 1 := fun j ↦
    ch.sum_prob s ▸ single_le_sum (fun j _ ↦ ch.prob_nonneg s j) (mem_univ j)
  set K := ∑ j, ch.prob s j * log (ch.prob s j) with hK
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      K - ch.prob s j₀ * log (t * ch.prob s j₀) ≤ C := fun t ht₀ ht₁ ↦ by
    refine le_trans ?_ (ch.sum_log_div_mix_le hP hC hPC s ht₀ ht₁)
    have h1 : ch.prob s j₀ * log (t * ch.prob s j₀) =
        ∑ j, if j = j₀ then ch.prob s j₀ * log (t * ch.prob s j₀) else 0 := by simp
    rw [h1, hK, ← sum_sub_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rcases (ch.prob_nonneg s j).eq_or_lt with hj | hj
    · have : j ≠ j₀ := by rintro rfl; exact hj₀.ne hj
      simp [← hj, this]
    have hpos : 0 < (1 - t) * ch.outputLaw P j + t * ch.prob s j :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq.1 j)) (mul_pos ht₀ hj)
    rw [log_div hj.ne' hpos.ne', mul_sub]
    split_ifs with h
    · subst h
      simp [h0]
    · have h2 : log ((1 - t) * ch.outputLaw P j + t * ch.prob s j) ≤ 0 := by
        refine log_nonpos hpos.le ?_
        nlinarith [hle1 j, hple1 j]
      nlinarith [mul_nonneg hj.le (neg_nonneg.2 h2)]
  set B := |C - K + ch.prob s j₀ * log (ch.prob s j₀)| + 1 with hB
  have hBpos : 0 < B := by positivity
  have h3 := key (exp (-(B / ch.prob s j₀))) (exp_pos _)
    (exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hBpos hj₀)))
  rw [log_mul (exp_pos _).ne' hj₀.ne', log_exp, mul_add, mul_neg, mul_div_cancel₀ _ hj₀.ne'] at h3
  linarith [le_abs_self (C - K + ch.prob s j₀ * log (ch.prob s j₀))]

private theorem sum_log_div_le_of_isGreatest {P : X → ℝ}
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ} (hC : IsGreatest ch.inputRates C)
    (hPC : ch.mutualInfoOf P = C) (s : X) :
    ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) ≤ C := by
  have hlim : Tendsto (fun t : ℝ ↦ ∑ j, ch.prob s j *
      log (ch.prob s j / ((1 - t) * ch.outputLaw P j + t * ch.prob s j))) (𝓝[>] 0)
      (𝓝 (∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j))) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    rcases (ch.prob_nonneg s j).eq_or_lt with hj | hj
    · simp [← hj]
    have hqj := ch.outputLaw_pos_of_isGreatest hP hC hPC s hj
    have hc : ContinuousAt (fun t : ℝ ↦ ch.prob s j *
        log (ch.prob s j / ((1 - t) * ch.outputLaw P j + t * ch.prob s j))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.log (continuousAt_const.div (by fun_prop) ?_) ?_)
      · simpa using hqj.ne'
      · simpa using ⟨hj.ne', hqj.ne'⟩
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  exact ch.sum_log_div_mix_le hP hC hPC s ht.1 ht.2

/-- **The conditions of Kuhn and Tucker** (Gallager 1968, Theorem 4.5.1). A law `P` has the largest
value `C` of `I(P)` if and only if, for every input `s`, `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) = C` when
`Pₛ > 0`, and, when `Pₛ = 0`, every output of `s` has `qⱼ > 0` and
`∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) ≤ C`.

The conditions are sufficient by Gibbs' inequality against `q`. They are necessary because the rate
of `(1 - t) P + t δₛ` is at least `(1 - t) C + t ∑ⱼ pₛ(j) log (pₛ(j) / q⁽ᵗ⁾ⱼ)`, `q⁽ᵗ⁾` the law of
its output, and at most `C`: let `t` tend to zero. -/
theorem isGreatest_iff_kkt {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ} :
    (IsGreatest ch.inputRates C ∧ ch.mutualInfoOf P = C) ↔
      ∀ s, (0 < P s → ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = C) ∧
        (P s = 0 → (∀ j, 0 < ch.prob s j → 0 < ch.outputLaw P j) ∧
          ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) ≤ C) := by
  constructor
  · rintro ⟨hC, hPC⟩ s
    have hle := ch.sum_log_div_le_of_isGreatest hP hC hPC
    refine ⟨fun hs ↦ ?_, fun _ ↦ ⟨fun j ↦ ch.outputLaw_pos_of_isGreatest hP hC hPC s, hle s⟩⟩
    have h1 := ch.mutualInfoOf_eq_sum hP
    have h2 : ∑ s, P s * ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) =
        ∑ s, P s * C := by rw [← h1, ← sum_mul, hP.2, hPC, one_mul]
    have h3 := (sum_eq_sum_iff_of_le fun s _ ↦
      mul_le_mul_of_nonneg_left (hle s) (hP.1 s)).1 h2 s (mem_univ s)
    exact mul_left_cancel₀ hs.ne' h3
  · intro h
    have hq : ∀ s j, 0 < ch.prob s j → 0 < ch.outputLaw P j := fun s j hj ↦ by
      by_cases hs : P s = 0
      · exact ((h s).2 hs).1 j hj
      · exact ch.outputLaw_pos hP.1 hs hj
    have hle : ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) ≤ C := fun s ↦ by
      by_cases hs : P s = 0
      · exact ((h s).2 hs).2
      · exact ((h s).1 ((hP.1 s).lt_of_ne' hs)).le
    have hPC : ch.mutualInfoOf P = C := by
      rw [ch.mutualInfoOf_eq_sum hP]
      calc _ = ∑ s, P s * C := sum_congr rfl fun s _ ↦ by
            by_cases hs : P s = 0
            · simp [hs]
            · rw [(h s).1 ((hP.1 s).lt_of_ne' hs)]
        _ = C := by rw [← sum_mul, hP.2, one_mul]
    refine ⟨⟨⟨P, hP.1, hP.2, hPC.symm⟩, ?_⟩, hPC⟩
    rintro r ⟨P', h₀, h₁, rfl⟩
    calc _ ≤ ∑ s, P' s * ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) :=
          ch.mutualInfoOf_le_sum ⟨h₀, h₁⟩ (ch.outputLaw_isProb hP) fun i j _ ↦ hq i j
      _ ≤ ∑ s, P' s * C := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle s) (h₀ s)
      _ = C := by rw [← sum_mul, h₁, one_mul]

/-- The channel on blocks of `n` symbols: the block `x` is received as the block `y` with
probability `∏ₖ p_{xₖ}(yₖ)`. -/
def blockChannel (n : ℕ) : MemorylessChannel (Fin n → X) (Fin n → Y) where
  prob x y := ch.blockProb x y
  prob_nonneg _ _ := prod_nonneg fun _ _ ↦ ch.prob_nonneg _ _
  sum_prob x := sum_prod_law (p := fun k ↦ ch.prob (x k)) fun k ↦ ch.sum_prob (x k)

omit [Fintype X] in
private theorem log_blockProb_div {n : ℕ} {x : Fin n → X} {y : Fin n → Y} {q : Y → ℝ}
    (hq : ∀ k j, 0 < ch.prob (x k) j → 0 < q j) (h : ch.blockProb x y ≠ 0) :
    log (ch.blockProb x y / ∏ k, q (y k)) = ∑ k, log (ch.prob (x k) (y k) / q (y k)) := by
  have h' : ∀ k, 0 < ch.prob (x k) (y k) := fun k ↦
    (ch.prob_nonneg _ _).lt_of_ne' (prod_ne_zero_iff.1 h k (mem_univ k))
  rw [blockProb, ← prod_div_distrib, log_prod]
  exact fun k _ ↦ (div_pos (h' k) (hq k _ (h' k))).ne'

omit [Fintype X] in
private theorem sum_blockProb_mul_log_div {n : ℕ} {x : Fin n → X} {q : Y → ℝ}
    (hq : ∀ k j, 0 < ch.prob (x k) j → 0 < q j) :
    ∑ y, ch.blockProb x y * log (ch.blockProb x y / ∏ k, q (y k)) =
      ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / q j) := by
  rw [← sum_prod_law_mul_sum (p := fun k ↦ ch.prob (x k)) (fun k ↦ ch.sum_prob (x k))
    fun k j ↦ log (ch.prob (x k) j / q j)]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases h : ch.blockProb x y = 0
  · rw [h, zero_mul]
    rw [blockProb] at h
    rw [h, zero_mul]
  · rw [ch.log_blockProb_div hq h]
    rfl

private theorem outputLaw_blockChannel (P : X → ℝ) (n : ℕ) (y : Fin n → Y) :
    (ch.blockChannel n).outputLaw (fun x ↦ ∏ k, P (x k)) y = ∏ k, ch.outputLaw P (y k) := by
  simp only [outputLaw, blockChannel, blockProb, ← prod_mul_distrib]
  exact sum_prod_apply fun k i ↦ P i * ch.prob i (y k)

/-- If `P` attains the largest value `C` of `I(P)`, blocks of `n` independent inputs of law `P`
attain the largest value for the channel on blocks of `n` symbols, `n C`: the conditions of Kuhn and
Tucker for the blocks are sums of those for the letters. -/
theorem isGreatest_blockChannel {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) (n : ℕ) :
    IsGreatest (ch.blockChannel n).inputRates (n * C) ∧
      (ch.blockChannel n).mutualInfoOf (fun x ↦ ∏ k, P (x k)) = n * C := by
  classical
  have hk := (ch.isGreatest_iff_kkt hP).1 ⟨hC, hPC⟩
  have hq : ∀ s j, 0 < ch.prob s j → 0 < ch.outputLaw P j := fun s j ↦
    ch.outputLaw_pos_of_isGreatest hP hC hPC s
  have hle := ch.sum_log_div_le_of_isGreatest hP hC hPC
  have hD : ∀ x : Fin n → X, ∑ y, (ch.blockChannel n).prob x y * log ((ch.blockChannel n).prob x y /
      (ch.blockChannel n).outputLaw (fun x ↦ ∏ k, P (x k)) y) =
      ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / ch.outputLaw P j) := fun x ↦ by
    simp only [outputLaw_blockChannel]
    exact ch.sum_blockProb_mul_log_div fun k ↦ hq (x k)
  refine (isGreatest_iff_kkt _ ⟨fun x ↦ prod_nonneg fun k _ ↦ hP.1 _,
    sum_prod_law fun _ ↦ hP.2⟩).2 fun x ↦ ⟨fun hx ↦ ?_, fun _ ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
  · rw [hD, sum_congr rfl fun k _ ↦ (hk (x k)).1
      ((hP.1 _).lt_of_ne' (prod_ne_zero_iff.1 hx.ne' k (mem_univ k)))]
    simp
  · rw [outputLaw_blockChannel]
    exact prod_pos fun k _ ↦ hq (x k) _
      ((ch.prob_nonneg _ _).lt_of_ne'
        (prod_ne_zero_iff.1 (show ∏ k, ch.prob (x k) (y k) ≠ 0 from hy.ne') k (mem_univ k)))
  · rw [hD]
    simpa using sum_le_sum fun k (_ : k ∈ univ) ↦ hle (x k)

private theorem jointLaw_toFiniteStateChannel {S : Type*} [Fintype S] (src : UnifilarSource S X)
    (μ : S → ℝ) (N : ℕ) :
    ch.toFiniteStateChannel.jointLaw src (FiniteStateChannel.indepLaw μ fun _ ↦ 1) N =
      (ch.blockChannel N).jointOf fun x ↦ src.wordProb μ x := by
  funext xy
  simp only [FiniteStateChannel.jointLaw, FiniteStateChannel.indepLaw, jointOf, blockChannel,
    UnifilarSource.wordProb, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  simp [← blockProb_toFiniteStateChannel]

/-- **The capacity of a memoryless channel** is the largest value of `I(P)` over the laws of a
single input (Shannon 1948; Cover and Thomas, Section 7.9). A source of independent letters attains
it, and the conditions of Kuhn and Tucker for blocks (`isGreatest_blockChannel`) bound the rate of
every source. -/
theorem isCapacityFrom_iff_isGreatest [Nonempty X] {C : ℝ} :
    ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C ↔ IsGreatest ch.inputRates C := by
  classical
  obtain ⟨C₀, hC₀⟩ := ch.exists_isGreatest_inputRates
  obtain ⟨P, hP₀, hP₁, hPC⟩ := hC₀.1
  have hle : ∀ {n : ℕ} (src : UnifilarSource (Fin n) X) (μ : Fin n → ℝ),
      MarkovChain.IsStationary src.stateMatrix μ → ∀ N : ℕ,
        mutualInfo (ch.toFiniteStateChannel.jointLaw src
          (FiniteStateChannel.indepLaw μ fun _ ↦ 1) N) ≤ N * C₀ := fun src μ hμ N ↦ by
    have hν : (∀ z, 0 ≤ FiniteStateChannel.indepLaw μ (fun _ : Unit ↦ (1 : ℝ)) z) ∧
        ∑ z, FiniteStateChannel.indepLaw μ (fun _ : Unit ↦ (1 : ℝ)) z = 1 :=
      ⟨fun z ↦ by simpa [FiniteStateChannel.indepLaw] using hμ.1 z.1, by
        simpa [FiniteStateChannel.indepLaw, Fintype.sum_prod_type] using hμ.2.1⟩
    have hw := marginalFst_isProb (ch.toFiniteStateChannel.jointLaw_nonneg_sum src hν N)
    rw [jointLaw_toFiniteStateChannel] at hw ⊢
    rw [marginalFst_jointOf] at hw
    exact (ch.isGreatest_blockChannel ⟨hP₀, hP₁⟩ hC₀ hPC.symm N).1.2 ⟨_, hw.1, hw.2, rfl⟩
  have hLUB : ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C₀ := by
    constructor
    · rintro R ⟨n, src, μ, hμ, hR⟩
      refine le_of_tendsto hR ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [div_le_iff₀ (by exact_mod_cast hN), mul_comm]
      exact hle src μ hμ N
    · intro b hb
      let src : UnifilarSource (Fin 1) X :=
        { prob := fun _ ↦ P
          prob_nonneg := fun _ ↦ hP₀
          sum_prob := fun _ ↦ hP₁
          next := fun _ _ ↦ 0 }
      have hword : ∀ N, (fun x : Fin N → X ↦ src.wordProb (fun _ ↦ 1) x) =
          fun x ↦ ∏ k, P (x k) := fun N ↦ by
        have h : ∀ (l : List X) (s : Fin 1), src.probFrom s l = (l.map P).prod := by
          intro l
          induction l with
          | nil => intro s; rfl
          | cons a l ih => intro s; simp [UnifilarSource.probFrom, ih, src]
        funext x
        simp [UnifilarSource.wordProb, h, List.prod_ofFn]
      refine hb ⟨1, src, fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp, ?_⟩, ?_⟩
      · funext t
        simp [Matrix.vecMul, dotProduct, UnifilarSource.stateMatrix, Subsingleton.elim _ t, src,
          hP₁]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        rw [jointLaw_toFiniteStateChannel, hword]
        have h := (ch.isGreatest_blockChannel ⟨hP₀, hP₁⟩ hC₀ hPC.symm N).2
        rw [mutualInfoOf] at h
        rw [h, mul_div_cancel_left₀]
        exact_mod_cast hN.ne'
  exact ⟨fun h ↦ h.unique hLUB ▸ hC₀, fun h ↦ h.unique hC₀ ▸ hLUB⟩

/-- The first `n` lines of a finite-state source have probabilities that sum to one. -/
private theorem sum_pathProbFrom {S E L : Type*} [Fintype E] [DecidableEq S]
    (F : FiniteStateSource S E L) (n : ℕ) (s : S) :
    ∑ l : Fin n → E, F.pathProbFrom s (List.ofFn l) = 1 := by
  induction n generalizing s with
  | zero => simp [FiniteStateSource.pathProbFrom]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ ↦ E), Fintype.sum_prod_type, ← F.sum_prob s,
      sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    have h : ∀ l : Fin n → E, F.pathProbFrom s (List.ofFn ((Fin.consEquiv fun _ ↦ E) (e, l))) =
        if F.fromState e = s then F.prob e * F.pathProbFrom (F.toState e) (List.ofFn l) else 0 :=
      fun l ↦ by simp [Fin.consEquiv, List.ofFn_succ, FiniteStateSource.pathProbFrom]
    simp only [h]
    split_ifs
    · rw [← mul_sum, ih, mul_one]
    · simp

/-- The first `n` letters of a finite-state source, from every law of its initial state, have
nonnegative probabilities that sum to one. -/
theorem _root_.InformationTheory.FiniteStateSource.letterLaw_isProb {S E L : Type*} [Fintype S]
    [Fintype E] [Fintype L] [DecidableEq S] [DecidableEq L] (F : FiniteStateSource S E L)
    {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (n : ℕ) :
    (∀ w : Fin n → L, 0 ≤ F.letterLaw μ w) ∧ ∑ w : Fin n → L, F.letterLaw μ w = 1 := by
  refine ⟨fun w ↦ sum_nonneg fun l _ ↦ sum_nonneg fun s _ ↦
    mul_nonneg (hμ.1 s) (F.pathProbFrom_nonneg s _), ?_⟩
  simp only [FiniteStateSource.letterLaw]
  rw [sum_fiberwise univ (fun l : Fin n → E ↦ F.label ∘ l) fun l ↦ F.lineLaw μ l]
  simp only [FiniteStateSource.lineLaw]
  rw [sum_comm]
  simp only [← mul_sum, sum_pathProbFrom, mul_one, hμ.2]

private theorem mutualInfoOf_nonneg {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    0 ≤ ch.mutualInfoOf P := by
  have hsum : ∑ ij, ch.jointOf P ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [jointOf, ← mul_sum, ch.sum_prob, mul_one, hP.2]
  have h := (condEntropy_le_entropy_marginalSnd (p := ch.jointOf P)
    ⟨ch.jointOf_nonneg hP.1, hsum⟩).1
  rw [mutualInfoOf_eq_sub ch hP.1]
  exact sub_nonneg.2 h

/-- **The capacity of a memoryless channel over all sources** is the largest value of `I(P)` over
the laws of a single input (Shannon 1948). By the conditions of Kuhn and Tucker for blocks
(`isGreatest_blockChannel`), the rate of `n` symbols is at most `n` times this value for every law
of the input block; a source of independent letters attains it. -/
theorem isCapacityFromAll_iff_isGreatest [Nonempty X] [DecidableEq X] {C : ℝ} :
    ch.toFiniteStateChannel.IsCapacityFromAll (fun _ ↦ 1) C ↔ IsGreatest ch.inputRates C := by
  obtain ⟨C₀, hC₀⟩ := ch.exists_isGreatest_inputRates
  obtain ⟨P, hP₀, hP₁, hPC⟩ := hC₀.1
  have hjoint : ∀ {n m : ℕ} (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ) (N : ℕ),
      mutualInfo (ch.toFiniteStateChannel.jointLawFS F μ (fun _ ↦ 1) N) =
        (ch.blockChannel N).mutualInfoOf fun x ↦ F.letterLaw μ x := fun F μ N ↦ by
    rw [mutualInfoOf]
    congr 1
    funext xy
    simp [FiniteStateChannel.jointLawFS, jointOf, blockChannel, blockProb_toFiniteStateChannel]
  have hLUB : ch.toFiniteStateChannel.IsCapacityFromAll (fun _ ↦ 1) C₀ := by
    constructor
    · rintro R ⟨n, m, F, μ, hμ, rfl⟩
      simp only [hjoint]
      refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun N ↦
        div_nonneg (mutualInfoOf_nonneg _ (F.letterLaw_isProb hμ N)) N.cast_nonneg) ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [div_le_iff₀ (by exact_mod_cast hN), mul_comm]
      have hw := F.letterLaw_isProb hμ N
      exact (ch.isGreatest_blockChannel ⟨hP₀, hP₁⟩ hC₀ hPC.symm N).1.2 ⟨_, hw.1, hw.2, rfl⟩
    · intro b hb
      let e := Fintype.equivFin X
      let F : FiniteStateSource (Fin 1) (Fin (Fintype.card X)) X :=
        { fromState := fun _ ↦ 0
          toState := fun _ ↦ 0
          label := e.symm
          prob := fun i ↦ P (e.symm i)
          prob_nonneg := fun i ↦ hP₀ _
          sum_prob := fun s ↦ by
            simp only [Subsingleton.elim (0 : Fin 1) s, filter_true]
            rw [e.symm.sum_comp P, hP₁] }
      have hpath : ∀ (l : List (Fin (Fintype.card X))) (s : Fin 1),
          F.pathProbFrom s l = (l.map fun i ↦ P (e.symm i)).prod := by
        intro l
        induction l with
        | nil => intro s; simp [FiniteStateSource.pathProbFrom]
        | cons a l ih =>
          intro s
          rw [FiniteStateSource.pathProbFrom, ite_eq_left (Subsingleton.elim _ _), ih,
            List.map_cons, List.prod_cons]
      have hletter : ∀ N, (fun x : Fin N → X ↦ F.letterLaw (fun _ ↦ 1) x) =
          fun x ↦ ∏ k, P (x k) := fun N ↦ by
        funext x
        have hx : ∀ l : Fin N → Fin (Fintype.card X), F.label ∘ l = x ↔ l = e ∘ x := fun l ↦
          ⟨fun h ↦ by rw [← h]; funext k; exact (e.apply_symm_apply (l k)).symm,
            fun h ↦ by rw [h]; funext k; exact e.symm_apply_apply (x k)⟩
        simp only [FiniteStateSource.letterLaw, hx, FiniteStateSource.lineLaw, hpath]
        simp [filter_eq', List.prod_ofFn]
      refine hb ⟨1, _, F, fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp⟩,
        Eq.symm (Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_))⟩
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [hjoint, hletter, (ch.isGreatest_blockChannel ⟨hP₀, hP₁⟩ hC₀ hPC.symm N).2,
        mul_div_cancel_left₀]
      exact_mod_cast hN.ne'
  exact ⟨fun h ↦ h.unique hLUB ▸ hC₀, fun h ↦ h.unique hC₀ ▸ hLUB⟩

/-- For a memoryless channel the capacity over all sources is the capacity over the stationary
unifilar sources. -/
theorem isCapacityFromAll_iff_isCapacityFrom [Nonempty X] [DecidableEq X] {C : ℝ} :
    ch.toFiniteStateChannel.IsCapacityFromAll (fun _ ↦ 1) C ↔
      ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C :=
  ch.isCapacityFromAll_iff_isGreatest.trans ch.isCapacityFrom_iff_isGreatest.symm

section Square

variable [DecidableEq X]

/-- If `∑ₛ hₛₜ pₛⱼ = δₜⱼ`, also `∑ₜ pₛₜ hᵣₜ = δₛᵣ`. -/
private theorem sum_prob_mul_of_inverse (ch : MemorylessChannel X X) {h : Matrix X X ℝ}
    (hh : ∀ t j, ∑ s, h s t * ch.prob s j = if t = j then 1 else 0) (s r : X) :
    ∑ t, ch.prob s t * h r t = if s = r then 1 else 0 := by
  have h1 : h.transpose * Matrix.of ch.prob = 1 := by
    ext t j
    simp [Matrix.mul_apply, Matrix.one_apply, hh]
  have h2 := congrArg (fun A : Matrix X X ℝ ↦ A s r) (mul_eq_one_comm.1 h1)
  simpa [Matrix.mul_apply, Matrix.one_apply] using h2

/-- **The solution with the inverse matrix.** Let `h` satisfy `∑ₛ hₛₜ pₛⱼ = δₜⱼ`. If
`Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)` is a law (nonnegative, of sum one), then `C` is
the largest value of `I`, attained at `P`. -/
theorem isGreatest_of_eq_inverse_formula (ch : MemorylessChannel X X) {h : Matrix X X ℝ}
    (hh : ∀ t j, ∑ s, h s t * ch.prob s j = if t = j then 1 else 0) {C : ℝ} {P : X → ℝ}
    (hPeq : ∀ i, P i = ∑ t, h i t *
      exp (-C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j)))
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    IsGreatest ch.inputRates C ∧ ch.mutualInfoOf P = C := by
  set E : X → ℝ := fun t ↦
    exp (-C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j)) with hE
  have hq : ch.outputLaw P = E := by
    funext j
    have hPE : ∀ i, P i = ∑ t, h i t * E t := hPeq
    calc ∑ i, P i * ch.prob i j = ∑ t, E t * ∑ i, h i t * ch.prob i j := by
          simp only [hPE, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ by ring
      _ = E j := by simp [hh]
  have hh' := ch.sum_prob_mul_of_inverse hh
  have hD : ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = C := fun s ↦ by
    have h1 : ∑ j, ch.prob s j * log (E j) = -C + ∑ j, ch.prob s j * log (ch.prob s j) := by
      calc _ = -C * ∑ r, ∑ j, ch.prob s j * h r j +
            ∑ r, (∑ j, ch.prob s j * h r j) * ∑ k, ch.prob r k * log (ch.prob r k) := by
            simp only [hE, log_exp, mul_add, sum_add_distrib]
            congr 1
            · rw [sum_comm, mul_sum]
              exact sum_congr rfl fun j _ ↦ by rw [← mul_sum]; ring
            · simp only [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun r _ ↦ ?_
              rw [mul_assoc, mul_sum]
              simp only [mul_sum, mul_assoc]
        _ = _ := by simp [hh']
    have h2 : ∀ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) =
        ch.prob s j * log (ch.prob s j) - ch.prob s j * log (E j) := fun j ↦ by
      by_cases hj : ch.prob s j = 0
      · simp [hj]
      · rw [hq, log_div hj (exp_pos _).ne', mul_sub]
    simp only [h2, sum_sub_distrib, h1]
    ring
  exact (ch.isGreatest_iff_kkt hP).2 fun s ↦
    ⟨fun _ ↦ hD s, fun _ ↦ ⟨fun j _ ↦ hq ▸ exp_pos _, (hD s).le⟩⟩

/-- Conversely, let `h` satisfy `∑ₛ hₛₜ pₛⱼ = δₜⱼ`. A positive law `P` of largest value `C` of `I`
is `Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)`. -/
theorem eq_inverse_formula_of_isGreatest (ch : MemorylessChannel X X) {h : Matrix X X ℝ}
    (hh : ∀ t j, ∑ s, h s t * ch.prob s j = if t = j then 1 else 0) {P : X → ℝ}
    (hP : (∀ i, 0 < P i) ∧ ∑ i, P i = 1) {C : ℝ} (hC : IsGreatest ch.inputRates C)
    (hPC : ch.mutualInfoOf P = C) :
    ∀ i, P i = ∑ t, h i t *
      exp (-C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j)) := by
  have hP' : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 := ⟨fun i ↦ (hP.1 i).le, hP.2⟩
  obtain ⟨μ, hμ⟩ := ch.exists_multiplier_of_isGreatest hP hC hPC
  have hk : ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = C := fun s ↦
    (hμ s).trans ((ch.mutualInfoOf_eq_of_forall_sum_eq hP' hμ).symm.trans hPC)
  have hq : ∀ t, 0 < ch.outputLaw P t := fun t ↦ by
    refine ((ch.outputLaw_isProb hP').1 t).lt_of_ne' fun h0 ↦ ?_
    have h1 : ∀ s, ch.prob s t = 0 := fun s ↦ by
      by_contra hne
      exact (ch.outputLaw_pos hP'.1 (hP.1 s).ne' ((ch.prob_nonneg s t).lt_of_ne' hne)).ne' h0
    have h2 := hh t t
    simp [h1] at h2
  -- the equations, multiplied by the inverse matrix and summed
  have hlog : ∀ t, log (ch.outputLaw P t) =
      -C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j) := fun t ↦ by
    have h1 : ∑ s, h s t * ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) =
        ∑ s, h s t * C := sum_congr rfl fun s _ ↦ by rw [hk s]
    have h2 : ∀ s, ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) =
        ∑ j, ch.prob s j * log (ch.prob s j) - ∑ j, ch.prob s j * log (ch.outputLaw P j) :=
      fun s ↦ by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : ch.prob s j = 0
        · simp [hj]
        · rw [log_div hj (hq j).ne', mul_sub]
    have h3 : ∑ s, h s t * ∑ j, ch.prob s j * log (ch.outputLaw P j) =
        log (ch.outputLaw P t) := by
      calc _ = ∑ j, (∑ s, h s t * ch.prob s j) * log (ch.outputLaw P j) := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            simp only [mul_assoc]
        _ = _ := by simp [hh]
    simp only [h2, mul_sub, sum_sub_distrib, h3] at h1
    have h4 : ∑ s, h s t * ∑ j, ch.prob s j * log (ch.prob s j) =
        ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j) := by simp only [mul_sum, mul_assoc]
    rw [h4, ← sum_mul] at h1
    linarith
  intro i
  calc P i = ∑ k, P k * ∑ t, ch.prob k t * h i t := by simp [ch.sum_prob_mul_of_inverse hh]
    _ = ∑ t, h i t * ch.outputLaw P t := by
        simp only [outputLaw, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ = _ := sum_congr rfl fun t _ ↦ by rw [← hlog, exp_log (hq t)]

end Square

/-- **Channels with the same probabilities for each input and each output.** If the rows of the
matrix are rearrangements of one another, `H_x(y)` is the entropy of the row of `i₀` for every law
of the input; if moreover the columns are rearrangements of one another, the equally probable
inputs make the outputs equally probable, and the capacity is `log m - H(p_{i₀})`, `m` the number
of outputs. -/
theorem isGreatest_of_symmetric [Nonempty X] (i₀ : X)
    (hrow : ∀ i i', ∃ σ : Equiv.Perm Y, ∀ j, ch.prob i' j = ch.prob i (σ j))
    (hcol : ∀ j j', ∃ τ : Equiv.Perm X, ∀ i, ch.prob i j' = ch.prob (τ i) j) :
    (∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
        condEntropy (ch.jointOf P) = entropy (ch.prob i₀)) ∧
      entropy (ch.outputLaw fun _ ↦ 1 / (Fintype.card X : ℝ)) = log (Fintype.card Y) ∧
      IsGreatest ch.inputRates (log (Fintype.card Y) - entropy (ch.prob i₀)) := by
  have hcond : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
      condEntropy (ch.jointOf P) = entropy (ch.prob i₀) := fun P _ hP₁ ↦ by
    have h1 : ∀ i, ∑ j, ch.prob i j * log (ch.prob i j) = -entropy (ch.prob i₀) := fun i ↦ by
      obtain ⟨σ, hσ⟩ := hrow i₀ i
      rw [← entropy_comp_equiv σ, entropy, ← sum_neg_distrib]
      simp [hσ, negMulLog]
    simp only [condEntropy_jointOf, mul_assoc, ← mul_sum, h1]
    rw [← sum_mul, hP₁]
    ring
  have hcX : (Fintype.card X : ℝ) ≠ 0 := by simp
  have hunif : (∀ _ : X, (0 : ℝ) ≤ 1 / (Fintype.card X : ℝ)) ∧
      ∑ _ : X, 1 / (Fintype.card X : ℝ) = 1 := ⟨fun _ ↦ by positivity, by simp⟩
  have hout := ch.outputLaw_isProb hunif
  have hentropy : entropy (ch.outputLaw fun _ ↦ 1 / (Fintype.card X : ℝ)) =
      log (Fintype.card Y) := by
    refine (entropy_le_log_card hout).2.2 fun j ↦ ?_
    have hconst : ∀ j', ch.outputLaw (fun _ ↦ 1 / (Fintype.card X : ℝ)) j' =
        ch.outputLaw (fun _ ↦ 1 / (Fintype.card X : ℝ)) j := fun j' ↦ by
      obtain ⟨τ, hτ⟩ := hcol j j'
      simp only [outputLaw, hτ]
      exact Equiv.sum_comp τ fun i ↦ 1 / (Fintype.card X : ℝ) * ch.prob i j
    have h1 := hout.2
    simp only [hconst, sum_const, card_univ, nsmul_eq_mul] at h1
    exact eq_one_div_of_mul_eq_one_right h1
  refine ⟨hcond, hentropy, ⟨fun _ ↦ 1 / (Fintype.card X : ℝ), hunif.1, hunif.2, ?_⟩, ?_⟩
  · rw [mutualInfoOf_eq_sub ch hunif.1, hentropy, hcond _ hunif.1 hunif.2]
  · rintro r ⟨P, h₀, h₁, rfl⟩
    rw [mutualInfoOf_eq_sub ch h₀, hcond P h₀ h₁]
    linarith [(entropy_le_log_card (ch.outputLaw_isProb ⟨h₀, h₁⟩)).1]

section Groups

variable {G : Type*} [Fintype G] [DecidableEq G] (g : X → G) (g' : Y → G)

/-- The total probability of the inputs of the group `n`. -/
private noncomputable def groupProb (P : X → ℝ) (n : G) : ℝ := ∑ i with g i = n, P i

/-- The law of the inputs within the group `n`. -/
private noncomputable def groupLaw (P : X → ℝ) (n : G) : X → ℝ :=
  fun i ↦ if g i = n then P i / groupProb g P n else 0

omit [Fintype G] in
private theorem groupProb_mul_groupLaw {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) (n : G) (i : X) :
    groupProb g P n * groupLaw g P n i = if g i = n then P i else 0 := by
  unfold groupLaw
  split_ifs with h
  · by_cases h0 : groupProb g P n = 0
    · rw [h0, zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg fun i _ ↦ hP i).1 h0 i (by simp [h])).symm
    · rw [mul_div_cancel₀ _ h0]
  · simp

omit [Fintype G] in
private theorem groupLaw_nonneg {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) (n : G) (i : X) :
    0 ≤ groupLaw g P n i := by
  unfold groupLaw
  split_ifs
  · exact div_nonneg (hP i) (sum_nonneg fun i _ ↦ hP i)
  · exact le_rfl

omit [Fintype G] in
private theorem sum_groupLaw {P : X → ℝ} {n : G} (h : groupProb g P n ≠ 0) :
    ∑ i, groupLaw g P n i = 1 := by
  simp only [groupLaw, ← sum_filter, ← sum_div]
  exact div_self h

private theorem sum_groupProb (P : X → ℝ) : ∑ n, groupProb g P n = ∑ i, P i :=
  sum_fiberwise univ g P

/-- **The grouping of the entropy.** With `Pₙ` the total probability of the group `n` and `P⁽ⁿ⁾` the
law within it, `I(P) = H(P₁, P₂, …) + ∑ₙ Pₙ I(P⁽ⁿ⁾)`, when no input is received as an output of
another group. -/
private theorem mutualInfoOf_eq_entropy_add (hsep : ∀ i j, g i ≠ g' j → ch.prob i j = 0)
    {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ch.mutualInfoOf P = entropy (groupProb g P) +
      ∑ n, groupProb g P n * ch.mutualInfoOf (groupLaw g P n) := by
  have hmix : ∀ i, P i = ∑ n, groupProb g P n * groupLaw g P n i := fun i ↦ by
    simp [groupProb_mul_groupLaw g hP]
  have hout : ∀ j, ch.outputLaw P j =
      ∑ n, groupProb g P n * ch.outputLaw (groupLaw g P n) j := fun j ↦ by
    simp only [outputLaw, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hmix i, sum_mul]
    simp only [mul_assoc]
  have hzero : ∀ n j, g' j ≠ n → ch.outputLaw (groupLaw g P n) j = 0 := fun n j hj ↦
    sum_eq_zero fun i _ ↦ by
      by_cases hi : g i = n
      · rw [hsep i j (by rw [hi]; exact hj.symm), mul_zero]
      · simp [groupLaw, hi]
  have hneg : ∀ j, negMulLog (ch.outputLaw P j) =
      ∑ n, (ch.outputLaw (groupLaw g P n) j * negMulLog (groupProb g P n) +
        groupProb g P n * negMulLog (ch.outputLaw (groupLaw g P n) j)) := fun j ↦ by
    rw [hout, sum_eq_single (g' j), sum_eq_single (g' j), negMulLog_mul]
    · intro n _ hn
      simp [hzero n j hn.symm]
    · simp
    · intro n _ hn
      simp [hzero n j hn.symm]
    · simp
  have hsum : ∀ n, ∑ j, ch.outputLaw (groupLaw g P n) j * negMulLog (groupProb g P n) =
      negMulLog (groupProb g P n) := fun n ↦ by
    by_cases h0 : groupProb g P n = 0
    · simp [h0]
    · rw [← sum_mul, (ch.outputLaw_isProb ⟨groupLaw_nonneg g hP n, sum_groupLaw g h0⟩).2, one_mul]
  have hfirst : ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) =
      ∑ n, groupProb g P n *
        ∑ i, ∑ j, groupLaw g P n i * ch.prob i j * log (ch.prob i j) := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hmix i, sum_mul, sum_mul]
    simp only [mul_assoc]
  rw [ch.mutualInfoOf_eq_add hP, hfirst]
  simp only [ch.mutualInfoOf_eq_add (groupLaw_nonneg g hP _), hneg, mul_add, sum_add_distrib]
  have hswap : ∑ j, ∑ n, ch.outputLaw (groupLaw g P n) j * negMulLog (groupProb g P n) =
      entropy (groupProb g P) := by
    rw [sum_comm]
    exact sum_congr rfl fun n _ ↦ hsum n
  have hswap' : ∑ j, ∑ n, groupProb g P n * negMulLog (ch.outputLaw (groupLaw g P n) j) =
      ∑ n, groupProb g P n * ∑ j, negMulLog (ch.outputLaw (groupLaw g P n) j) := by
    rw [sum_comm]
    simp only [mul_sum]
  rw [hswap, hswap']
  ring

/-- **Channels with separated groups.** Let the inputs and outputs fall into groups `g i`, `g' j`,
no input being received as an output of another group, and let `Cₙ` be the capacity of the group
`n`, the largest `I(P)` over the laws `P` carried by its inputs. Then the capacity is
`C = log ∑ₙ e^{Cₙ}`, and a law `P` attains it if and only if the total probability of each group `n`
is `e^{Cₙ} / ∑ₘ e^{Cₘ}` and the law within each group, normalized, attains `Cₙ`. The rate is
`H(P₁, P₂, …) + ∑ₙ Pₙ I(P⁽ⁿ⁾)`, by the grouping of the entropy, at most `∑ₙ Pₙ (Cₙ - log Pₙ)`, and
Gibbs' inequality against the law `e^{Cₙ} / ∑ₘ e^{Cₘ}` gives the largest value and the laws that
attain it. -/
theorem isGreatest_of_groups [Nonempty X]
    (hsep : ∀ i j, g i ≠ g' j → ch.prob i j = 0) (Cg : G → ℝ)
    (hCg : ∀ n, IsGreatest {r | ∃ P : X → ℝ, (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧
      (∀ i, g i ≠ n → P i = 0) ∧ r = ch.mutualInfoOf P} (Cg n)) :
    IsGreatest ch.inputRates (log (∑ n, exp (Cg n))) ∧
      ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
        (ch.mutualInfoOf P = log (∑ n, exp (Cg n)) ↔
          (∀ n, ∑ i with g i = n, P i = exp (Cg n) / ∑ m, exp (Cg m)) ∧
            ∀ n, ch.mutualInfoOf (fun i ↦ if g i = n then P i / ∑ i' with g i' = n, P i' else 0) =
              Cg n) := by
  have hGne : Nonempty G := ⟨g (Classical.arbitrary X)⟩
  set Z := ∑ n, exp (Cg n) with hZdef
  have hZ : 0 < Z := sum_pos (fun n _ ↦ exp_pos _) univ_nonempty
  have hu : (∀ n, 0 ≤ exp (Cg n) / Z) ∧ ∑ n, exp (Cg n) / Z = 1 :=
    ⟨fun n ↦ by positivity, by rw [← sum_div, div_self hZ.ne']⟩
  have hupos : ∀ n, 0 < exp (Cg n) / Z := fun n ↦ by positivity
  -- the bound within a group
  have hin : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∀ n, groupProb g P n ≠ 0 →
      ch.mutualInfoOf (groupLaw g P n) ≤ Cg n := fun P hP n hn ↦
    (hCg n).2 ⟨_, groupLaw_nonneg g hP n, sum_groupLaw g hn, fun i hi ↦ by simp [groupLaw, hi], rfl⟩
  have hw : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
      (∀ n, 0 ≤ groupProb g P n) ∧ ∑ n, groupProb g P n = 1 := fun P h₀ h₁ ↦
    ⟨fun n ↦ sum_nonneg fun i _ ↦ h₀ i, by rw [sum_groupProb, h₁]⟩
  have hin' : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∀ n,
      groupProb g P n * ch.mutualInfoOf (groupLaw g P n) ≤ groupProb g P n * Cg n :=
    fun P hP n ↦ by
      by_cases hn : groupProb g P n = 0
      · simp [hn]
      · exact mul_le_mul_of_nonneg_left (hin P hP n hn) (sum_nonneg fun i _ ↦ hP i)
  have hgibbs : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
      entropy (groupProb g P) + ∑ n, groupProb g P n * Cg n ≤ log Z ∧
        (entropy (groupProb g P) + ∑ n, groupProb g P n * Cg n = log Z ↔
          ∀ n, groupProb g P n = exp (Cg n) / Z) := fun P h₀ h₁ ↦ by
    have h := entropy_le_neg_sum_mul_log (hw P h₀ h₁) hu fun n hn ↦ absurd hn (hupos n).ne'
    have he : -∑ n, groupProb g P n * log (exp (Cg n) / Z) =
        log Z - ∑ n, groupProb g P n * Cg n := by
      simp only [log_div (exp_pos _).ne' hZ.ne', log_exp, mul_sub, sum_sub_distrib, ← sum_mul,
        (hw P h₀ h₁).2]
      ring
    rw [he] at h
    exact ⟨by linarith [h.1], by rw [← h.2]; constructor <;> intro h' <;> linarith⟩
  have hiff : ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
      (ch.mutualInfoOf P = log Z ↔ (∀ n, groupProb g P n = exp (Cg n) / Z) ∧
        ∀ n, ch.mutualInfoOf (groupLaw g P n) = Cg n) := fun P h₀ h₁ ↦ by
    have h1 := ch.mutualInfoOf_eq_entropy_add g g' hsep h₀
    have h2 := sum_le_sum fun n (_ : n ∈ univ) ↦ hin' P h₀ n
    have h3 := hgibbs P h₀ h₁
    constructor
    · intro h
      have hu' := h3.2.1 (le_antisymm h3.1 (by linarith))
      refine ⟨hu', fun n ↦ ?_⟩
      have h4 := (sum_eq_sum_iff_of_le fun n (_ : n ∈ univ) ↦ hin' P h₀ n).1
        (le_antisymm h2 (by linarith [h3.1])) n (mem_univ n)
      exact mul_left_cancel₀ (by rw [hu']; exact (hupos n).ne') h4
    · rintro ⟨hu', hI⟩
      rw [h1]
      simp only [hI]
      exact h3.2.2 hu'
  refine ⟨⟨?_, ?_⟩, hiff⟩
  · choose A hA₀ hA₁ hAn hAC using fun n ↦ (hCg n).1
    let P : X → ℝ := fun i ↦ exp (Cg (g i)) / Z * A (g i) i
    have hP₀ : ∀ i, 0 ≤ P i := fun i ↦ mul_nonneg (hupos _).le (hA₀ _ _)
    have hgr : ∀ n, groupProb g P n = exp (Cg n) / Z := fun n ↦ by
      calc _ = ∑ i with g i = n, exp (Cg n) / Z * A n i :=
            sum_congr rfl fun i hi ↦ by simp only [P, (mem_filter.1 hi).2]
        _ = exp (Cg n) / Z * ∑ i, A n i := by
            rw [← mul_sum, sum_filter_of_ne fun i _ hi ↦ by
              by_contra h
              exact hi (hAn n i h)]
        _ = _ := by rw [hA₁, mul_one]
    have hP₁ : ∑ i, P i = 1 := by
      rw [← sum_groupProb g P, sum_congr rfl fun n _ ↦ hgr n, hu.2]
    refine ⟨P, hP₀, hP₁, ((hiff P hP₀ hP₁).2 ⟨hgr, fun n ↦ ?_⟩).symm⟩
    have : groupLaw g P n = A n := by
      funext i
      unfold groupLaw
      split_ifs with h
      · subst h
        rw [hgr, mul_div_cancel_left₀ _ (hupos _).ne']
      · exact (hAn n i h).symm
    rw [this, hAC]
  · rintro r ⟨P, h₀, h₁, rfl⟩
    rw [ch.mutualInfoOf_eq_entropy_add g g' hsep h₀]
    linarith [sum_le_sum fun n (_ : n ∈ univ) ↦ hin' P h₀ n, (hgibbs P h₀ h₁).1]

end Groups

section Typical

/-- A bound, for all inputs `s`, of the variance of `log (pₛ(j) / qⱼ)` when `s` is sent. -/
private noncomputable def varBound (P : X → ℝ) : ℝ :=
  ∑ s, ∑ j, ch.prob s j * (log (ch.prob s j / ch.outputLaw P j) -
    ∑ j', ch.prob s j' * log (ch.prob s j' / ch.outputLaw P j')) ^ 2

/-- **The weak law for the noise.** When the block `x` is sent, `∑ₖ log (p(yₖ | xₖ) / q(yₖ))`
differs from its mean by `n ε` or more with probability at most `V / (n ε²)`. -/
private theorem sum_blockProb_deviation_le (P : X → ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ y : Fin n → Y with n * ε ≤ |∑ k, log (ch.prob (x k) (y k) / ch.outputLaw P (y k)) -
        ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / ch.outputLaw P j)|,
      ch.blockProb x y ≤ ch.varBound P / (n * ε ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := sum_prod_law_deviation_le (p := fun k ↦ ch.prob (x k))
    (fun k ↦ ch.prob_nonneg (x k)) (fun k ↦ ch.sum_prob (x k))
    (fun k j ↦ log (ch.prob (x k) j / ch.outputLaw P j)) (fun k ↦ rfl) (V := ch.varBound P)
    (fun k ↦ single_le_sum (f := fun s ↦ ∑ j, ch.prob s j *
      (log (ch.prob s j / ch.outputLaw P j) -
        ∑ j', ch.prob s j' * log (ch.prob s j' / ch.outputLaw P j')) ^ 2)
      (fun s _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (ch.prob_nonneg s j) (sq_nonneg _))
      (mem_univ (x k))) hε
  rw [Fintype.card_fin] at h
  exact h

/-- **The weak law for the inputs.** The blocks of independent letters of law `P` are
equipartitioned at the entropy `H(P)`. -/
private theorem isEquipartitioned_prod {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    IsEquipartitioned (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) := by
  classical
  intro δ hδ
  set V := ∑ i, P i * (log (P i) - ∑ i', P i' * log (P i')) ^ 2 with hV
  have hH : entropy P = -∑ i, P i * log (P i) := by simp [entropy, negMulLog]
  refine squeeze_zero' (.of_forall fun n ↦ sum_nonneg fun x _ ↦ prod_nonneg fun k _ ↦ hP.1 _)
    (g := fun n : ℕ ↦ V / δ ^ 2 / n) ?_ (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := sum_prod_law_deviation_le (ι := Fin n) (p := fun _ ↦ P) (fun _ ↦ hP.1)
    (fun _ ↦ hP.2) (fun _ i ↦ log (P i)) (fun _ ↦ rfl) (V := V) (fun _ ↦ le_rfl) hδ
  rw [Fintype.card_fin] at h
  rw [div_div, mul_comm (δ ^ 2)]
  refine le_trans ?_ h
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun x _ ↦ ?_
  have hx0 : 0 ≤ ∏ k, P (x k) := prod_nonneg fun k _ ↦ hP.1 _
  by_cases hx : ∏ k, P (x k) = 0
  · simp [hx]
  have hxpos := hx0.lt_of_ne' hx
  by_cases ht : x ∈ typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) δ n
  · simp only [ht, not_true_eq_false, ite_false]
    split_ifs <;> simp [hx0]
  · have hdev : n * δ ≤ |∑ k, log (P (x k)) - ∑ _k : Fin n, ∑ i, P i * log (P i)| := by
      by_contra hlt
      refine ht (mem_typicalSet.2 ⟨hxpos, ?_⟩)
      rw [not_le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have he : log (∏ k, P (x k))⁻¹ / n - entropy P =
          -((∑ k, log (P (x k)) - n * ∑ i, P i * log (P i)) / n) := by
        rw [log_inv, log_prod fun k _ ↦ prod_ne_zero_iff.1 hx k (mem_univ k), hH]
        field_simp
        ring
      rw [he, abs_neg, abs_div, abs_of_pos hn', div_lt_iff₀ hn', mul_comm δ]
      exact hlt
    simp only [ht, hdev, not_false_eq_true, ite_true, le_refl]

open Classical in
/-- **The fan of the reasonable causes of an output.** Let `P` attain the capacity `C`, and let
`H_y(x) = H(P) - C` be the equivocation. With each output `y` of `n` symbols goes a set `F y` of at
most `exp (n (H_y(x) + 2δ))` high probability inputs, such that each high probability input `x` is
in the fan of its output but for a probability at most `V / (n δ²)`: the `x` with
`p(x) p(y | x) / q(y) ≥ exp (-n (H_y(x) + 2δ))`. -/
private theorem exists_fan {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ F : (Fin n → Y) → Finset (Fin n → X),
      (∀ y, F y ⊆ typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) δ n) ∧
      (∀ y, (#(F y) : ℝ) ≤ exp (n * (entropy P - C + 2 * δ))) ∧
      ∀ x ∈ typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) δ n,
        ∑ y with x ∉ F y, ch.blockProb x y ≤ ch.varBound P / (n * δ ^ 2) := by
  set A := typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) δ n with hA
  set p : (Fin n → X) → ℝ := fun x ↦ ∏ k, P (x k) with hp
  set Q : (Fin n → Y) → ℝ := fun y ↦ ∏ k, ch.outputLaw P (y k) with hQ
  set b := exp (-(n * (entropy P - C + 2 * δ))) with hb
  have hp₀ : ∀ x, 0 ≤ p x := fun x ↦ prod_nonneg fun k _ ↦ hP.1 _
  have hq := ch.outputLaw_isProb hP
  have hQ₀ : ∀ y, 0 ≤ Q y := fun y ↦ prod_nonneg fun k _ ↦ hq.1 _
  have hW₀ : ∀ x y, 0 ≤ ch.blockProb (N := n) x y := fun x y ↦
    prod_nonneg fun k _ ↦ ch.prob_nonneg _ _
  have hpost₀ : ∀ x y, 0 ≤ p x * ch.blockProb x y / Q y := fun x y ↦
    div_nonneg (mul_nonneg (hp₀ x) (hW₀ x y)) (hQ₀ y)
  have hdom : ∀ s j, 0 < ch.prob s j → 0 < ch.outputLaw P j := fun s j ↦
    ch.outputLaw_pos_of_isGreatest hP hC hPC s
  refine ⟨fun y ↦ A.filter fun x ↦ b ≤ p x * ch.blockProb x y / Q y,
    fun y ↦ filter_subset _ _, fun y ↦ ?_, fun x hx ↦ ?_⟩
  · -- the probabilities of the causes of `y` sum to one at most
    have h1 := card_nsmul_le_sum (A.filter fun x ↦ b ≤ p x * ch.blockProb x y / Q y)
      (fun x ↦ p x * ch.blockProb x y / Q y) b fun x hx ↦ (mem_filter.1 hx).2
    have h2 : ∑ x, p x * ch.blockProb x y / Q y ≤ 1 := by
      have h3 : ∑ x, p x * ch.blockProb x y = Q y := ch.outputLaw_blockChannel P n y
      rw [← sum_div, h3]
      exact div_self_le_one _
    have h4 := h1.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ ↦ hpost₀ x y).trans h2)
    rw [nsmul_eq_mul] at h4
    have hbe : b * exp (n * (entropy P - C + 2 * δ)) = 1 := by rw [hb, ← exp_add]; simp
    calc _ = _ * (b * exp (n * (entropy P - C + 2 * δ))) := by rw [hbe, mul_one]
      _ ≤ 1 * exp (n * (entropy P - C + 2 * δ)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h4 (exp_pos _).le
      _ = _ := one_mul _
  · obtain ⟨hpx, -⟩ := exp_lt_of_mem_typicalSet hn hx
    have hpx' : 0 < p x := (mem_typicalSet.1 hx).1
    refine le_trans ?_ (ch.sum_blockProb_deviation_le P hn x hδ)
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hxy : ch.blockProb x y = 0
    · simp [hxy]
    by_cases hF : x ∈ A.filter fun x ↦ b ≤ p x * ch.blockProb x y / Q y
    · simp only [hF, not_true_eq_false, ite_false]
      split_ifs <;> simp [hW₀]
    refine le_of_eq (Eq.trans (ite_eq_left hF) (ite_eq_left ?_).symm)
    by_contra hlt
    rw [not_le] at hlt
    refine hF (mem_filter.2 ⟨hx, ?_⟩)
    -- the mean is `n C`, by the equations of the capacity
    have hmean : ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / ch.outputLaw P j) = n * C := by
      rw [sum_congr rfl fun k _ ↦ (((ch.isGreatest_iff_kkt hP).1 ⟨hC, hPC⟩) (x k)).1
        ((hP.1 _).lt_of_ne' (prod_ne_zero_iff.1 hpx'.ne' k (mem_univ k)))]
      simp
    rw [hmean, ← ch.log_blockProb_div (fun k ↦ hdom (x k)) hxy] at hlt
    have hWpos := (hW₀ x y).lt_of_ne' hxy
    have hQpos : 0 < Q y := prod_pos fun k _ ↦ hdom (x k) _
      ((ch.prob_nonneg _ _).lt_of_ne' (prod_ne_zero_iff.1 hxy k (mem_univ k)))
    have h5 : exp (n * (C - δ)) ≤ ch.blockProb x y / Q y := by
      rw [← le_log_iff_exp_le (div_pos hWpos hQpos)]
      have := (abs_lt.1 hlt).1
      change n * (C - δ) ≤ log (ch.blockProb x y / ∏ k, ch.outputLaw P (y k))
      linarith
    calc b = exp (-(n * (entropy P + δ))) * exp (n * (C - δ)) := by
          rw [← exp_add, hb]
          congr 1
          ring
      _ ≤ p x * (ch.blockProb x y / Q y) :=
          mul_le_mul hpx.le h5 (exp_pos _).le hpx'.le
      _ = _ := (mul_div_assoc _ _ _).symm

/-- `(⌈e^{n R}⌉ - 1) e^{-n (C - 3δ)} ≤ e^{-n δ}` for `δ = (C - R) / 4`. -/
private theorem ceil_sub_one_mul_le {C R : ℝ} (n : ℕ) :
    ((⌈exp (n * R)⌉₊ : ℝ) - 1) * exp (-(n * (C - 3 * ((C - R) / 4)))) ≤
      exp (-(n * ((C - R) / 4))) := by
  have h := (Nat.ceil_lt_add_one (exp_pos (n * R)).le).le
  calc _ ≤ exp (n * R) * exp (-(n * (C - 3 * ((C - R) / 4)))) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

private theorem tendsto_exp_neg_nat_mul {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ exp (-(n * δ))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

private theorem tendsto_div_nat_mul (V a : ℝ) :
    Tendsto (fun n : ℕ ↦ V / (n * a)) atTop (𝓝 0) := by
  simpa only [mul_comm _ a, ← div_div] using tendsto_const_div_atTop_nhds_zero_nat (V / a)

/-- **Random coding with the high probability inputs.** For `R < C` and `q > 0`, for all large `n`,
some association of `⌈e^{n R}⌉` messages with inputs of `n` symbols has a probability of error at
most `q`. The inputs of the messages are chosen at random in the high probability group of inputs,
each with the same probability; the average of the probability of error is less than `q`, so one of
the codes has a probability of error less than `q`. -/
private theorem eventually_exists_codeError_le {C : ℝ} (hC : IsGreatest ch.inputRates C) {R : ℝ}
    (hR : R < C) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X,
      codeError (ch.blockProb (N := n)) c ≤ q := by
  classical
  obtain ⟨P, hP₀, hP₁, hPC⟩ := hC.1
  have hP := And.intro hP₀ hP₁
  set δ := (C - R) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ch.varBound P / (n * δ ^ 2) + 2 * exp (-(n * δ))) atTop
      (𝓝 (0 + 2 * 0)) :=
    (tendsto_div_nat_mul _ _).add ((tendsto_exp_neg_nat_mul hδ).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hq,
    (isEquipartitioned_prod hP δ hδ).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hsmall hhalf
  obtain ⟨F, hFA, hFcard, hFx⟩ := ch.exists_fan hP hC hPC.symm hn hδ
  set A := typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) δ n with hA
  -- the high probability group has at least `(1/2) exp (n (H - δ))` members
  have hAcard : 1 / 2 * exp (n * (entropy P - δ)) ≤ #A := by
    have h1 : ∑ x : Fin n → X, ∏ k, P (x k) = 1 := sum_prod_law fun _ ↦ hP₁
    rw [← sum_filter_add_sum_filter_not univ (· ∈ A), filter_mem_eq_inter, univ_inter] at h1
    have h2 := sum_le_card_nsmul A (fun x ↦ ∏ k, P (x k)) _ fun x hx ↦
      (exp_lt_of_mem_typicalSet hn hx).2.le
    rw [nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) h2
    linarith
  have hApos : (0 : ℝ) < #A := lt_of_lt_of_le (by positivity) hAcard
  set μ : (Fin n → X) → ℝ := fun x ↦ if x ∈ A then 1 / (#A : ℝ) else 0 with hμ
  have hμ₀ : ∀ x, 0 ≤ μ x := fun x ↦ by simp only [hμ]; split_ifs <;> positivity
  have hμ₁ : ∑ x, μ x = 1 := by
    simp only [hμ, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hApos.ne'
  have hW₀ : ∀ (x : Fin n → X) (y : Fin n → Y), 0 ≤ ch.blockProb x y :=
    (ch.blockChannel n).prob_nonneg
  have hW : ∀ x : Fin n → X, ∑ y : Fin n → Y, ch.blockProb x y = 1 := (ch.blockChannel n).sum_prob
  -- the probability that a message lies in a fan
  have hβ : ∀ y, ∑ x ∈ F y, μ x ≤ 2 * exp (-(n * (C - 3 * δ))) := fun y ↦ by
    calc ∑ x ∈ F y, μ x = #(F y) * (1 / (#A : ℝ)) := by
          rw [sum_congr rfl fun x hx ↦ ite_eq_left (hFA y hx), sum_const, nsmul_eq_mul]
      _ ≤ exp (n * (entropy P - C + 2 * δ)) * (1 / (1 / 2 * exp (n * (entropy P - δ)))) :=
          mul_le_mul (hFcard y) (one_div_le_one_div_of_le (by positivity) hAcard) (by positivity)
            (exp_pos _).le
      _ = _ := by
          rw [one_div, mul_inv, ← exp_neg, mul_left_comm, ← exp_add]
          norm_num
          ring
  have hM : 0 < ⌈exp (n * R)⌉₊ := Nat.ceil_pos.2 (exp_pos _)
  have havg : ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X, (∏ m, μ (c m)) *
      codeError (ch.blockProb (N := n)) c ≤ ∑ x, μ x * ∑ y with x ∉ F y, ch.blockProb x y +
        ((⌈exp (n * R)⌉₊ : ℝ) - 1) * (2 * exp (-(n * (C - 3 * δ)))) := by
    convert sum_law_mul_codeError_le hW₀ hW hμ₀ hμ₁ F hβ hM
  have hfirst : ∑ x, μ x * ∑ y with x ∉ F y, ch.blockProb x y ≤ ch.varBound P / (n * δ ^ 2) := by
    calc _ ≤ ∑ x, μ x * (ch.varBound P / (n * δ ^ 2)) := sum_le_sum fun x _ ↦ by
          by_cases hx : x ∈ A
          · exact mul_le_mul_of_nonneg_left (hFx x hx) (hμ₀ x)
          · simp [hμ, hx]
      _ = _ := by rw [← sum_mul, hμ₁, one_mul]
  have hsecond := ceil_sub_one_mul_le (C := C) (R := R) n
  rw [← hδdef] at hsecond
  by_contra! hne
  have hge : q ≤ ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X, (∏ m, μ (c m)) *
      codeError (ch.blockProb (N := n)) c := by
    calc q = ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X, (∏ m, μ (c m)) * q := by
          rw [← sum_mul, sum_prod_law fun _ ↦ hμ₁, one_mul]
      _ ≤ _ := sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hne c).le
          (prod_nonneg fun m _ ↦ hμ₀ _)
  linarith

end Typical

section Decoding

variable [DecidableEq X]

/-- `g` decodes the set `S` of input blocks by maximum likelihood: from the received block `y` it
selects a block of `S` of largest probability of producing `y`, the most probable cause when the
blocks of `S` are equally probable. -/
def IsMLDecoder {n : ℕ} (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : Prop :=
  ∀ y, g y ∈ S ∧ ∀ x ∈ S, ch.blockProb x y ≤ ch.blockProb (g y) y

/-- The probability that `g` decodes wrongly, the blocks of `S` being sent with equal
probabilities. -/
noncomputable def decodingErrorProb {n : ℕ} (S : Finset (Fin n → X))
    (g : (Fin n → Y) → Fin n → X) : ℝ :=
  1 - (∑ x ∈ S, ∑ y with g y = x, ch.blockProb x y) / S.card

/-- `N(n, q)`: the largest number of input blocks of length `n` that can be used with equal
probabilities, decoded by maximum likelihood, with a probability of incorrect decoding at most
`q`. -/
noncomputable def maxReliableSignals (n : ℕ) (q : ℝ) : ℕ :=
  sSup {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
    S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q}

omit [Fintype X] in
private theorem sum_decoded_eq {n : ℕ} {S : Finset (Fin n → X)} {g : (Fin n → Y) → Fin n → X}
    (hg : ch.IsMLDecoder S g) :
    ∑ x ∈ S, ∑ y with g y = x, ch.blockProb x y = ∑ y, ch.blockProb (g y) y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := g) fun y _ ↦ (hg y).1]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y hy ↦ ?_
  rw [(mem_filter.1 hy).2]

private theorem bddAbove_reliable (n : ℕ) (q : ℝ) :
    BddAbove {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q} := by
  refine ⟨Fintype.card (Fin n → X), ?_⟩
  rintro m ⟨S, g, rfl, -⟩
  exact card_le_univ S

/-- The coding theorem: for `R < C` and large `n`, `N(n, q) ≥ (1 - q) e^{n R}`. A code with a
probability of error at most `q` uses at least the fraction `1 - q` of its messages with different
inputs, and its set of inputs has a probability of error at most `q`. -/
private theorem eventually_le_maxReliableSignals [Nonempty X] {C : ℝ}
    (hC : IsGreatest ch.inputRates C) {R : ℝ} (hR : R < C) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∀ᶠ n : ℕ in atTop, (1 - q) * exp (n * R) ≤ ch.maxReliableSignals n q := by
  filter_upwards [ch.eventually_exists_codeError_le hC hR hq₀] with n hc
  set M := ⌈exp (n * R)⌉₊ with hMdef
  obtain ⟨c, hc⟩ := hc
  have hM : 0 < M := Nat.ceil_pos.2 (exp_pos _)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set S : Finset (Fin n → X) := univ.image c with hS
  have hSne : S.Nonempty := univ_nonempty.image c
  choose g hgS hgmax using fun y : Fin n → Y ↦ S.exists_max_image (fun x ↦ ch.blockProb x y) hSne
  have hg : ch.IsMLDecoder S g := fun y ↦ ⟨hgS y, hgmax y⟩
  set T₀ := ∑ y, ch.blockProb (g y) y with hT
  have hK : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hKM : (#S : ℝ) ≤ M := by
    have : #S ≤ M := card_image_le.trans_eq (by simp)
    exact_mod_cast this
  have hsup : ∑ y, ⨆ m, ch.blockProb (c m) y ≤ T₀ :=
    sum_le_sum fun y _ ↦ ciSup_le fun m ↦ hgmax y _ (mem_image_of_mem c (mem_univ m))
  have hTM : (1 - q) * M ≤ T₀ := by
    rw [codeError, sub_le_comm, le_div_iff₀ hM'] at hc
    exact hc.trans hsup
  have hTK : T₀ ≤ #S := by
    rw [hT, ← ch.sum_decoded_eq hg]
    calc _ ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x _ ↦ by
          rw [← (ch.blockChannel n).sum_prob x]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun y _ _ ↦ (ch.blockChannel n).prob_nonneg x y
      _ = _ := by simp
  have herr : ch.decodingErrorProb S g ≤ q := by
    rw [decodingErrorProb, ch.sum_decoded_eq hg, sub_le_comm, le_div_iff₀ hK]
    exact (mul_le_mul_of_nonneg_left hKM (by linarith)).trans hTM
  have hle : #S ≤ ch.maxReliableSignals n q :=
    le_csSup (ch.bddAbove_reliable n q) ⟨S, g, rfl, hg, herr⟩
  calc (1 - q) * exp (n * R) ≤ (1 - q) * M :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by linarith)
    _ ≤ #S := hTM.trans hTK
    _ ≤ _ := by exact_mod_cast hle

/-- **The strong converse.** For `q < 1`, `ε > 0` and large `n`,
`N(n, q) ≤ 2 (1 - q)⁻¹ e^{n (C + ε)}`. Proof by comparison with the law `Q` of the output of the
independent inputs of a law that attains `C`: by the conditions of Kuhn and Tucker and Chebyshev's
inequality, whatever the block `x` sent, `p(y | x) < e^{n (C + ε)} Q(y)` but for a small
probability; so the blocks decoded correctly have a total probability at most
`|S| V / (n ε²) + e^{n (C + ε)}`, for every probability of error, averaged over the blocks. -/
private theorem eventually_maxReliableSignals_le [Nonempty X] {C : ℝ}
    (hC : IsGreatest ch.inputRates C) {q : ℝ} (hq₁ : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (ch.maxReliableSignals n q : ℝ) ≤ 2 / (1 - q) * exp (n * (C + ε)) := by
  obtain ⟨P, hP₀, hP₁, hPC⟩ := hC.1
  have hP := And.intro hP₀ hP₁
  have hq1 : 0 < 1 - q := by linarith
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using ch.sum_prob (Classical.arbitrary X)
  have hdom : ∀ s j, 0 < ch.prob s j → 0 < ch.outputLaw P j := fun s j ↦
    ch.outputLaw_pos_of_isGreatest hP hC hPC.symm s
  filter_upwards [eventually_gt_atTop 0, (tendsto_div_nat_mul (ch.varBound P)
    (ε ^ 2)).eventually_lt_const (half_pos hq1)] with n hn hsmall
  have hbound : ∀ m ∈ {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q},
      (m : ℝ) ≤ 2 / (1 - q) * exp (n * (C + ε)) := by
    rintro m ⟨S, g, rfl, hg, herr⟩
    set Q : (Fin n → Y) → ℝ := fun y ↦ ∏ k, ch.outputLaw P (y k) with hQ
    have hq := ch.outputLaw_isProb hP
    have hQ₀ : ∀ y, 0 ≤ Q y := fun y ↦ prod_nonneg fun k _ ↦ hq.1 _
    have hQ₁ : ∑ y, Q y = 1 := sum_prod_law fun _ ↦ hq.2
    have hW₀ : ∀ (x : Fin n → X) (y : Fin n → Y), 0 ≤ ch.blockProb x y :=
      (ch.blockChannel n).prob_nonneg
    have hK : (0 : ℝ) < #S := by
      exact_mod_cast card_pos.2 ⟨_, (hg (Classical.arbitrary _)).1⟩
    -- the outputs for which `p(y | x)` is large
    have hpt : ∀ x : Fin n → X, ∑ y with g y = x, ch.blockProb x y ≤
        ch.varBound P / (n * ε ^ 2) + ∑ y with g y = x, exp (n * (C + ε)) * Q y := fun x ↦ by
      refine le_trans ?_ (add_le_add_left (ch.sum_blockProb_deviation_le P hn x hε) _)
      set D : (Fin n → Y) → Prop := fun y ↦
        n * ε ≤ |∑ k, log (ch.prob (x k) (y k) / ch.outputLaw P (y k)) -
          ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / ch.outputLaw P j)| with hD
      change _ ≤ ∑ y with D y, ch.blockProb x y + _
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun y _ ↦ ?_
      have hE : 0 ≤ exp (n * (C + ε)) * Q y := mul_nonneg (exp_pos _).le (hQ₀ y)
      by_cases hgy : g y = x
      swap
      · simp only [hgy, ite_false, add_zero]
        split_ifs
        exacts [hW₀ x y, le_rfl]
      simp only [hgy, ite_true]
      by_cases hDy : D y
      · simp only [hDy, ite_true]
        linarith
      simp only [hDy, ite_false, zero_add]
      by_cases hxy : ch.blockProb x y = 0
      · rwa [hxy]
      have hWpos := (hW₀ x y).lt_of_ne' hxy
      have hQpos : 0 < Q y := prod_pos fun k _ ↦ hdom (x k) _
        ((ch.prob_nonneg _ _).lt_of_ne' (prod_ne_zero_iff.1 hxy k (mem_univ k)))
      have hmean : ∑ k, ∑ j, ch.prob (x k) j * log (ch.prob (x k) j / ch.outputLaw P j) ≤
          n * C := by
        simpa using sum_le_sum fun k (_ : k ∈ univ) ↦
          ch.sum_log_div_le_of_isGreatest hP hC hPC.symm (x k)
      rw [hD, not_le, ← ch.log_blockProb_div (fun k ↦ hdom (x k)) hxy] at hDy
      have h1 : log (ch.blockProb x y / Q y) ≤ n * (C + ε) := by
        have := (abs_lt.1 hDy).2
        change log (ch.blockProb x y / ∏ k, ch.outputLaw P (y k)) ≤ _
        linarith
      rwa [log_le_iff_le_exp (div_pos hWpos hQpos), div_le_iff₀ hQpos] at h1
    have hsum : ∑ x ∈ S, ∑ y with g y = x, ch.blockProb x y ≤
        #S * (ch.varBound P / (n * ε ^ 2)) + exp (n * (C + ε)) := by
      refine (sum_le_sum fun x _ ↦ hpt x).trans ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      refine add_le_add_right ?_ _
      rw [sum_fiberwise_of_maps_to (s := univ) (t := S) (g := g) fun y _ ↦ (hg y).1, ← mul_sum,
        hQ₁, mul_one]
    rw [decodingErrorProb, sub_le_comm, le_div_iff₀ hK] at herr
    have h2 := mul_le_mul_of_nonneg_left hsmall.le hK.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1]
    linarith
  have hne : {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q}.Nonempty ∨
      ch.maxReliableSignals n q = 0 := by
    by_cases h : {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q}.Nonempty
    · exact .inl h
    · right
      rw [maxReliableSignals, Set.not_nonempty_iff_eq_empty.1 h]
      exact csSup_empty
  rcases hne with h | h
  · exact hbound _ (Nat.sSup_mem h (ch.bddAbove_reliable n q))
  · rw [h, Nat.cast_zero]
    positivity

/-- **The coding theorem and the strong converse.** For `0 < q < 1`, `log N(n, q) / n` tends to the
capacity. The lower bound is by random coding with the high probability inputs (Shannon 1948); the
upper bound by comparison with the law of the output of independent inputs that attain the capacity,
and Chebyshev's inequality. -/
theorem tendsto_log_maxReliableSignals [Nonempty X] {C : ℝ} (hC : IsGreatest ch.inputRates C)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ log (ch.maxReliableSignals n q) / n) atTop (𝓝 C) := by
  have hq1 : 0 < 1 - q := by linarith
  refine tendsto_div_of_forall_bounds (fun ε hε ↦ ⟨log (2 / (1 - q)), ?_⟩)
    fun ε hε ↦ ⟨log (1 - q), ?_⟩
  · filter_upwards [ch.eventually_maxReliableSignals_le hC hq₁ hε,
      ch.eventually_le_maxReliableSignals hC (sub_lt_self C hε) hq₀ hq₁] with n hup hlo
    have hpos : (0 : ℝ) < ch.maxReliableSignals n q := lt_of_lt_of_le (by positivity) hlo
    calc _ ≤ log (2 / (1 - q) * exp (n * (C + ε))) := log_le_log hpos hup
      _ = _ := by rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  · filter_upwards [ch.eventually_le_maxReliableSignals hC (sub_lt_self C hε) hq₀ hq₁] with n hlo
    calc _ = log ((1 - q) * exp (n * (C - ε))) := by
          rw [log_mul hq1.ne' (exp_pos _).ne', log_exp]
      _ ≤ _ := log_le_log (by positivity) hlo

end Decoding

/-- The probability that the code `c` of `M` codewords of length `n`, decoded by maximum
likelihood, decodes wrongly, the codewords being sent with equal probabilities:
`1 - (1/M) ∑_y maxₘ p(y | c m)`. -/
noncomputable def codebookErrorProb {M n : ℕ} (c : Fin M → Fin n → X) : ℝ :=
  1 - (∑ y : Fin n → Y, ⨆ m, ch.blockProb (c m) y) / M

/-- The probability of the code `c` when its letters are chosen independently with the law `P`. -/
noncomputable def randomCodebookProb (P : X → ℝ) {M n : ℕ} (c : Fin M → Fin n → X) : ℝ :=
  ∏ m, ∏ k, P (c m k)

/-- **Almost all codes are good.** Let `P` attain the capacity `C`, and `R < C`. For codes of
`⌈e^{n R}⌉` codewords of length `n` whose letters are chosen independently with the law `P`, the
probability that the code has a probability of error above `δ` tends to zero. -/
theorem tendsto_randomCodebook_errorProb {C : ℝ} (hC : IsGreatest ch.inputRates C) {P : X → ℝ}
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) (hPC : ch.mutualInfoOf P = C) {R : ℝ} (hR : R < C)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X with δ < ch.codebookErrorProb c,
      randomCodebookProb P c) atTop (𝓝 0) := by
  classical
  set γ := (C - R) / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  set r : ℕ → ℝ := fun n ↦ ∑ x : Fin n → X with
    x ∉ typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) γ n, ∏ k, P (x k) with hr
  have hr0 : Tendsto r atTop (𝓝 0) := isEquipartitioned_prod hP γ hγ
  have hlim : Tendsto (fun n : ℕ ↦ (r n + ch.varBound P / (n * γ ^ 2) + exp (-(n * γ))) / δ)
      atTop (𝓝 ((0 + 0 + 0) / δ)) :=
    ((hr0.add (tendsto_div_nat_mul _ _)).add (tendsto_exp_neg_nat_mul hγ)).div_const δ
  rw [add_zero, add_zero, zero_div] at hlim
  have hprob₀ : ∀ {n M : ℕ} (c : Fin M → Fin n → X), 0 ≤ randomCodebookProb P c := fun c ↦
    prod_nonneg fun m _ ↦ prod_nonneg fun k _ ↦ hP.1 _
  refine squeeze_zero' (.of_forall fun n ↦ sum_nonneg fun c _ ↦ hprob₀ c) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨F, hFA, hFcard, hFx⟩ := ch.exists_fan hP hC hPC hn hγ
  set A := typicalSet (fun n (x : Fin n → X) ↦ ∏ k, P (x k)) (entropy P) γ n with hA
  set μ : (Fin n → X) → ℝ := fun x ↦ ∏ k, P (x k) with hμ
  have hμ₀ : ∀ x, 0 ≤ μ x := fun x ↦ prod_nonneg fun k _ ↦ hP.1 _
  have hμ₁ : ∑ x, μ x = 1 := sum_prod_law fun _ ↦ hP.2
  have hW₀ : ∀ (x : Fin n → X) (y : Fin n → Y), 0 ≤ ch.blockProb x y :=
    (ch.blockChannel n).prob_nonneg
  have hW : ∀ x : Fin n → X, ∑ y : Fin n → Y, ch.blockProb x y = 1 := (ch.blockChannel n).sum_prob
  have hβ : ∀ y, ∑ x ∈ F y, μ x ≤ exp (-(n * (C - 3 * γ))) := fun y ↦ by
    calc ∑ x ∈ F y, μ x ≤ #(F y) * exp (-(n * (entropy P - γ))) := by
          rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun x hx ↦ (exp_lt_of_mem_typicalSet hn (hFA y hx)).2.le
      _ ≤ exp (n * (entropy P - C + 2 * γ)) * exp (-(n * (entropy P - γ))) :=
          mul_le_mul_of_nonneg_right (hFcard y) (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          ring
  set M := ⌈exp (n * R)⌉₊ with hMdef
  have hM : 0 < M := Nat.ceil_pos.2 (exp_pos _)
  have havg : ∑ c : Fin M → Fin n → X, randomCodebookProb P c * ch.codebookErrorProb c ≤
      ∑ x, μ x * ∑ y with x ∉ F y, ch.blockProb x y + ((M : ℝ) - 1) * exp (-(n * (C - 3 * γ))) := by
    convert sum_law_mul_codeError_le hW₀ hW hμ₀ hμ₁ F hβ hM
    · rfl
    · rfl
  have hfirst : ∑ x, μ x * ∑ y with x ∉ F y, ch.blockProb x y ≤
      r n + ch.varBound P / (n * γ ^ 2) := by
    have hV : 0 ≤ ch.varBound P / (n * γ ^ 2) := div_nonneg (sum_nonneg fun s _ ↦
      sum_nonneg fun j _ ↦ mul_nonneg (ch.prob_nonneg s j) (sq_nonneg _)) (by positivity)
    calc _ ≤ ∑ x, ((if x ∉ A then μ x else 0) + μ x * (ch.varBound P / (n * γ ^ 2))) := by
          refine sum_le_sum fun x _ ↦ ?_
          by_cases hx : x ∈ A
          · simpa [hx] using mul_le_mul_of_nonneg_left (hFx x hx) (hμ₀ x)
          · have h1 : ∑ y with x ∉ F y, ch.blockProb x y ≤ 1 := by
              rw [← hW x]
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ hW₀ x y
            have h2 := mul_le_mul_of_nonneg_left h1 (hμ₀ x)
            have h3 := mul_nonneg (hμ₀ x) hV
            simp only [hx, not_false_eq_true, ite_true]
            linarith
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hμ₁, one_mul, ← sum_filter]
  have hsecond := ceil_sub_one_mul_le (C := C) (R := R) n
  rw [← hγdef, ← hMdef] at hsecond
  -- the fraction of the codes far above the average is small
  rw [le_div_iff₀ hδ, sum_mul]
  calc _ ≤ ∑ c : Fin M → Fin n → X with δ < ch.codebookErrorProb c,
        randomCodebookProb P c * ch.codebookErrorProb c :=
        sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (mem_filter.1 hc).2.le (hprob₀ c)
    _ ≤ ∑ c : Fin M → Fin n → X, randomCodebookProb P c * ch.codebookErrorProb c :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ ↦
          mul_nonneg (hprob₀ c) (codeError_nonneg hW₀ hW c)
    _ ≤ _ := by linarith

end MemorylessChannel

end InformationTheory
