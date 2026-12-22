module

public import InformationTheory.Channels.MemoryCodeTheorem

/-! # Codes without memory for an indecomposable channel

An indecomposable channel forgets its initial state, so that one codebook is good from every state
in which a block may find it. The codebook is made of inputs of high probability of a source that
approaches the capacity, started in one state `v₀`; the starting pairs are `(v₀, α)` for all the
states `α` of the channel. A pair that a stationary law charges and that is reached from one of them
is reached from all of them: the laws of the pair of states from two of them merge, and a state
charged by a stationary law is reached from every state that it leads to. So the stationary law of
the joint process is the same from all of them, and the codebook of
`FiniteStateChannel.eventually_exists_codebooks` is good from every state of the channel.

The block codes obtained have the same bounds of the frequency of errors and of the equivocation
from every initial state of the channel (Blackwell, Breiman and Thomasian 1958; Gallager,
*Information Theory and Reliable Communication*, 1968, Section 5.9), and so for every number of
blocks.

## Main results

* `MarkovChain.IsStationary.exists_pow_pos_of_pow_pos`
* `FiniteStateChannel.IsIndecomposable.exists_pow_pos_of_isStationary`
* `MemoryCode.sendsFraction_of_isIndecomposable`
-/

@[expose] public section

open Filter Topology Finset

namespace MarkovChain

/-- **A state charged by a stationary law is reached from every state that it leads to.** The states
that lead to `v` receive mass only from themselves, and none of their mass can leave them. -/
theorem IsStationary.exists_pow_pos_of_pow_pos {T : Type*} [Fintype T] [DecidableEq T]
    {P : Matrix T T ℝ} (hP : P ∈ Matrix.rowStochastic ℝ T) {ν : T → ℝ} (hν : IsStationary P ν)
    {u v : T} (hv : 0 < ν v) {s : ℕ} (h : 0 < (P ^ s) v u) : ∃ s', 0 < (P ^ s') u v := by
  classical
  by_contra! hne
  have hM : ∀ (t : ℕ) x y, 0 ≤ (P ^ t) x y := fun t x y ↦
    Matrix.nonneg_of_mem_rowStochastic (pow_mem hP t)
  have hrow : ∀ x, ∑ y, (P ^ s) x y = 1 := fun x ↦
    Matrix.sum_row_of_mem_rowStochastic (pow_mem hP s) x
  set B : Finset T := {x | ∃ s', 0 < (P ^ s') x v} with hB
  have hvB : v ∈ B := mem_filter.2 ⟨mem_univ v, 0, by simp⟩
  have huB : u ∉ B := fun hu ↦ by
    obtain ⟨s', hs'⟩ := (mem_filter.1 hu).2
    exact absurd hs' (not_lt.2 (hne s'))
  have hle : ∀ x, ∑ y ∈ B, (P ^ s) x y ≤ if x ∈ B then 1 else 0 := fun x ↦ by
    split_ifs with hx
    · rw [← hrow x]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ hM s x y
    · refine le_of_eq (sum_eq_zero fun y hy ↦ ?_)
      by_contra h0
      obtain ⟨s', hs'⟩ := (mem_filter.1 hy).2
      refine hx (mem_filter.2 ⟨mem_univ x, s + s', ?_⟩)
      rw [pow_add, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos ((hM s x y).lt_of_ne' h0) hs') (single_le_sum
        (f := fun y ↦ (P ^ s) x y * (P ^ s') y v) (fun y _ ↦ mul_nonneg (hM _ _ _) (hM _ _ _))
        (mem_univ y))
  have hlt : ∑ y ∈ B, (P ^ s) v y < 1 := by
    rw [← hrow v]
    exact sum_lt_sum_of_subset (subset_univ _) (mem_univ u) huB h fun y _ _ ↦ hM s v y
  have hsum : ∑ y ∈ B, ν y < ∑ y ∈ B, ν y := by
    calc ∑ y ∈ B, ν y = ∑ y ∈ B, ∑ x, ν x * (P ^ s) x y := sum_congr rfl fun y _ ↦ by
          conv_lhs => rw [← hν.vecMul_pow s]
          rfl
      _ = ∑ x, ν x * ∑ y ∈ B, (P ^ s) x y := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
      _ < ∑ x, ν x * if x ∈ B then 1 else 0 := by
          refine sum_lt_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hle x) (hν.1 x))
            ⟨v, mem_univ v, ?_⟩
          rw [ite_eq_left hvB]
          exact mul_lt_mul_of_pos_left hlt hv
      _ = ∑ y ∈ B, ν y := by simp [sum_ite_mem]
  exact absurd hsum (lt_irrefl _)

end MarkovChain

namespace InformationTheory

namespace FiniteStateChannel

variable {V Q X Y : Type*} [Fintype V] [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq V]
  [DecidableEq Q]

/-- **The pairs of states charged by a stationary law are reached alike from all the states of an
indecomposable channel**: such a pair, reached from `(v₀, α)`, is reached from `(v₀, α₀)`. -/
theorem IsIndecomposable.exists_pow_pos_of_isStationary {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) (K : HMMKernel V X) {ν : V × Q → ℝ}
    (hν : MarkovChain.IsStationary (ch.feedKernel K).stateMatrix ν) {z : V × Q} (hz : 0 < ν z)
    {v₀ : V} {α α₀ : Q} {t : ℕ} (h : 0 < ((ch.feedKernel K).stateMatrix ^ t) (v₀, α) z) :
    ∃ t', 0 < ((ch.feedKernel K).stateMatrix ^ t') (v₀, α₀) z := by
  classical
  set P := (ch.feedKernel K).stateMatrix with hP
  have hPs : P ∈ Matrix.rowStochastic ℝ (V × Q) := (ch.feedKernel K).stateMatrix_mem_rowStochastic
  have hM : ∀ (t : ℕ) x y, 0 ≤ (P ^ t) x y := (ch.feedKernel K).pow_nonneg_stateMatrix
  obtain ⟨t₀, ht₀⟩ := hch.exists_sum_abs_vecMul_sub_le (half_pos h)
  -- the laws at time `t + t₀` from the two pairs
  have hsingle : ∀ (z₀ : V × Q), (∀ z, 0 ≤ (Pi.single z₀ (1 : ℝ) : V × Q → ℝ) z) ∧
      ∑ z, (Pi.single z₀ (1 : ℝ) : V × Q → ℝ) z = 1 := fun z₀ ↦
    ⟨fun z ↦ by by_cases hz : z = z₀ <;> simp [hz], by simp⟩
  have hmerge := ht₀ (t + t₀) (Nat.le_add_left _ _) K _ _ (hsingle (v₀, α)) (hsingle (v₀, α₀))
    fun s ↦ by
      by_cases hs : s = v₀ <;> simp [Pi.single_apply, hs]
  simp only [Matrix.single_one_vecMul, Matrix.row_apply, ← hP] at hmerge
  -- the pairs reached from `z` have a mass at least `P^t (v₀, α) z` from `(v₀, α)`
  set B : Finset (V × Q) := {x | ∃ s, 0 < (P ^ s) z x} with hB
  have h1 : (P ^ t) (v₀, α) z ≤ ∑ x ∈ B, (P ^ (t + t₀)) (v₀, α) x := by
    have h2 : ∑ x ∈ B, (P ^ t₀) z x = 1 := by
      rw [← Matrix.sum_row_of_mem_rowStochastic (pow_mem hPs t₀) z]
      refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
      by_contra h0
      exact hx (mem_filter.2 ⟨mem_univ x, t₀, (hM t₀ z x).lt_of_ne' h0⟩)
    calc (P ^ t) (v₀, α) z = ∑ x ∈ B, (P ^ t) (v₀, α) z * (P ^ t₀) z x := by
          rw [← mul_sum, h2, mul_one]
      _ ≤ _ := sum_le_sum fun x _ ↦ by
          rw [pow_add, Matrix.mul_apply]
          exact single_le_sum (f := fun y ↦ (P ^ t) (v₀, α) y * (P ^ t₀) y x)
            (fun y _ ↦ mul_nonneg (hM _ _ _) (hM _ _ _)) (mem_univ z)
  have h2 : ∑ x ∈ B, (P ^ (t + t₀)) (v₀, α) x - ∑ x ∈ B, (P ^ (t + t₀)) (v₀, α₀) x ≤
      (P ^ t) (v₀, α) z / 2 := by
    refine le_trans ?_ hmerge
    rw [← sum_sub_distrib]
    exact (sum_le_sum fun x _ ↦ le_abs_self _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ abs_nonneg _)
  have h3 : 0 < ∑ x ∈ B, (P ^ (t + t₀)) (v₀, α₀) x := by linarith
  obtain ⟨x, hx, hx'⟩ := (sum_pos_iff_of_nonneg fun x _ ↦ hM _ _ _).1 h3
  obtain ⟨s, hs⟩ := (mem_filter.1 hx).2
  obtain ⟨s', hs'⟩ := hν.exists_pow_pos_of_pow_pos hPs hz hs
  exact ⟨t + t₀ + s', (ch.feedKernel K).pow_add_pos hx' hs'⟩

end FiniteStateChannel

namespace MemoryCode

variable {S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] [DecidableEq Q] [DecidableEq X]
  (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E A)

/-- **Block codes for an indecomposable channel.** For an ergodic source of entropy `H` per letter
producing `r` letters per symbol and a fraction `θ` with `θ r H < C`, codes without memory send the
fraction `θ` of the letters, from every law of the initial state of the channel. -/
theorem sendsFraction_of_isIndecomposable (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hθC : θ * (r * H) < C) :
    SendsFraction Unit ch F μ r θ {ρ' | (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1} := by
  classical
  intro η hη
  have hH0 : 0 ≤ H := F.entropy_nonneg_of_tendsto ⟨hμ.1, hμ.2.1⟩ hH
  set g := C - θ * (r * H) with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨m, m', F₀, μ₀, R, hμ₀, hone, hR, hCR⟩ := hgood (g / 2) (by linarith)
  set K := F₀.hmmKernel with hK
  have hν₀ : (∀ z, 0 ≤ FiniteStateChannel.indepLaw μ₀ ρ z) ∧
      ∑ z, FiniteStateChannel.indepLaw μ₀ ρ z = 1 :=
    ⟨fun z ↦ mul_nonneg (hμ₀.1 _) (hρ.1 _), by
      simp [FiniteStateChannel.indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ₀.2]⟩
  rw [← ch.feedKernel_hmmKernel_stateMatrix, ← hK] at hone
  simp only [ch.jointLawFS_eq_pairLaw] at hR
  -- the starting pairs: one state of the source and all the states of the channel
  obtain ⟨v₀, -, hv₀⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
  obtain ⟨α₀, -, hα₀⟩ := exists_ne_zero_of_sum_ne_zero (hρ.2.trans_ne one_ne_zero)
  obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
  obtain ⟨a₀⟩ := F.hmmKernel.nonempty_letters s₁
  set 𝓡 : Finset (Fin m × Q) := {v₀} ×ˢ univ with h𝓡
  have hmem : ∀ α, (v₀, α) ∈ 𝓡 := fun α ↦ by simp [h𝓡]
  -- the number of letters sent is below what the source `F₀` carries
  set δ := g / (4 * (θ * r + 4)) with hδ
  have hθr : 0 < θ * r := mul_pos hθ₀ hr
  have hδ0 : 0 < δ := by positivity
  have hδg : δ * (θ * r + 4) = g / 4 := by rw [hδ]; field_simp
  have hκ := eventually_floor_mul_ceil_le (r := r) (θ := θ) (h := H + δ) (c := R - 4 * δ) hr
    hθ₀.le (by positivity) (by nlinarith)
  have hcode := ch.eventually_exists_codebooks K hν₀ hone hR (𝓡 := 𝓡) ⟨(v₀, α₀), hmem α₀⟩
    (fun ν hν hreach z hz ↦ by
      obtain ⟨⟨v, α⟩, hvα, t, ht⟩ := hreach z hz
      have hv : v = v₀ := (by simpa [h𝓡] using hvα : v₀ = v).symm
      rw [hv] at ht
      obtain ⟨t', ht'⟩ := hch.exists_pow_pos_of_isStationary K hν hz (α₀ := α₀) ht
      exact ⟨(v₀, α₀), t', mul_pos ((hμ₀.1 v₀).lt_of_ne' hv₀) ((hρ.1 α₀).lt_of_ne' hα₀), ht'⟩)
    F hF hμ hH (tendsto_floor_mul_ceil hr hθ₀) hδ0 hκ hη
  filter_upwards [hcode] with n hn
  obtain ⟨enc, dec, -, herr⟩ := hn
  have hk : ⌊θ * ⌈r * n⌉₊⌋₊ ≤ ⌈r * n⌉₊ :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hθ₁)
  refine ⟨ofPrefix hk a₀ (fun _ w ↦ (enc v₀ w).1) (fun _ _ ↦ ()) () dec, Set.univ,
    fun _ _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, fun z _ ↦ ?_⟩
  rw [nextMean_wrong_ofPrefix]
  exact herr (v₀, z.2.2) (hmem _) z.2.1

end MemoryCode

end InformationTheory
