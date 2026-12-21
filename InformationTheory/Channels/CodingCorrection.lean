module

public import InformationTheory.Channels.CodingExistence
public import InformationTheory.Channels.MemoryCodeBounds

/-! # The data that correct the errors of a channel

An observer sees the inputs `x` and the outputs `y` of the first `n` symbols of a source feeding a
channel, and sends one of `N` signals to a device that sees `y` and outputs the corrected input.
Shannon (1948, p. 408) counts the inputs that could reasonably have produced the
output: "there will be logarithmically `T H_y(x)` of the `M`'s which could reasonably have produced
each `M'`. Thus we have `T H_y(x)` binary digits to send each `T` seconds." The signal is the number
of the input in the fan of the reasonable causes of the output (`causeFan`), a noiseless code of
the input when the output is known.

When the rate `C'` of the signals is only equal to the equivocation `H_y(x)`, the fans of the
outputs of `n` symbols, of up to `e^{n (H_y(x) + 2δ)}` members, may outnumber the `e^{n C'}`
signals.
Shannon sends the digits "with `ε` frequency of errors on a channel of capacity `H_y(x)`". Here the
errors allowed are used at the start: the scheme corrects the first `(1 - θ) n` symbols, whose fans
have at most `e^{(1 - θ) n (H_y(x) + 2δ)} ≤ N` members, and leaves the last `θ n` as they are.

## Main results

* `HMMKernel.eventually_exists_correction`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- The members of a set of at most `N` elements are numbered by `Fin N`. -/
private theorem exists_numbering {W : Type*} [Nonempty W] (S : Finset W) {N : ℕ} (hN : 0 < N)
    (hS : #S ≤ N) : ∃ (num : W → Fin N) (find : Fin N → W), ∀ w ∈ S, find (num w) = w := by
  classical
  refine ⟨fun w ↦ if h : w ∈ S then Fin.castLE hS (S.equivFin ⟨w, h⟩) else ⟨0, hN⟩,
    fun j ↦ if h : (j : ℕ) < #S then S.equivFin.symm ⟨j, h⟩ else Classical.arbitrary W,
    fun w hw ↦ ?_⟩
  simp [hw]

namespace HMMKernel

variable {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq Z] [DecidableEq X]
  [DecidableEq Y] (K : HMMKernel Z (X × Y))

/-- The mean over `n` pairs of letters of a function of the first `n'` pairs. -/
private theorem sum_pairLaw_mul_castLE (ν : Z → ℝ) {n n' : ℕ} (hn : n' ≤ n)
    (h : (Fin n' → X) × (Fin n' → Y) → ℝ) :
    ∑ xy, K.pairLaw ν n xy * h (fun i ↦ xy.1 (Fin.castLE hn i), fun i ↦ xy.2 (Fin.castLE hn i)) =
      ∑ xy, K.pairLaw ν n' xy * h xy := by
  have h1 : ∀ (m : ℕ) (g : (Fin m → X) × (Fin m → Y) → ℝ), ∑ xy, K.pairLaw ν m xy * g xy =
      ∑ w, K.law ν m w * g (fun i ↦ (w i).1, fun i ↦ (w i).2) := fun m g ↦ by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
    rfl
  rw [h1 n fun xy ↦ h (fun i ↦ xy.1 (Fin.castLE hn i), fun i ↦ xy.2 (Fin.castLE hn i)), h1,
    ← sum_fiberwise univ fun (w : Fin n → X × Y) (i : Fin n') ↦ w (Fin.castLE hn i)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← K.sum_law_filter_castLE ν hn u, sum_mul]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [← (mem_filter.1 hw).2]

/-- A correction scheme for the first `n'` of `n` symbols, when every set `F y` of causes has at
most `N` members: the frequency of the errors that remain is at most the probability that the input
is not among the causes of its output, plus `(n - n') / n`. -/
private theorem exists_correction_le {ν : Z → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) {n n' N : ℕ}
    (hn : n' ≤ n) (hn0 : 0 < n) (hN : 0 < N) (F : (Fin n' → Y) → Finset (Fin n' → X))
    (hF : ∀ y, #(F y) ≤ N) :
    ∃ (f : (Fin n → X) × (Fin n → Y) → Fin N) (g : (Fin n → Y) → Fin N → Fin n → X),
      ∑ xy, K.pairLaw ν n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n ≤
        ∑ xy with xy.1 ∉ F xy.2, K.pairLaw ν n' xy + (n - n') / n := by
  obtain ⟨z₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hν.2.trans_ne one_ne_zero)
  obtain ⟨x₀, -⟩ := K.nonempty_letters z₁
  have : Nonempty X := ⟨x₀⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp := K.pairLaw_isProb hν n
  choose num find hfind using fun y ↦ exists_numbering (F y) hN (hF y)
  set f : (Fin n → X) × (Fin n → Y) → Fin N := fun xy ↦
    num (fun i ↦ xy.2 (Fin.castLE hn i)) fun i ↦ xy.1 (Fin.castLE hn i) with hf
  set g : (Fin n → Y) → Fin N → Fin n → X := fun y j k ↦
    if h : (k : ℕ) < n' then find (fun i ↦ y (Fin.castLE hn i)) j ⟨k, h⟩ else x₀ with hg
  refine ⟨f, g, ?_⟩
  -- the errors after the correction
  set bad : (Fin n' → X) × (Fin n' → Y) → ℝ := fun xy ↦ if xy.1 ∉ F xy.2 then 1 else 0 with hbad
  have hcount : ∀ xy : (Fin n → X) × (Fin n → Y),
      ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n ≤
        bad (fun i ↦ xy.1 (Fin.castLE hn i), fun i ↦ xy.2 (Fin.castLE hn i)) + (n - n') / n := by
    intro xy
    have hnn : (0 : ℝ) ≤ (n - n') / n :=
      div_nonneg (by rw [sub_nonneg]; exact_mod_cast hn) hnR.le
    by_cases h : (fun i ↦ xy.1 (Fin.castLE hn i)) ∈ F fun i ↦ xy.2 (Fin.castLE hn i)
    · have hsub : ({k | g xy.2 (f xy) k ≠ xy.1 k} : Finset (Fin n)) ⊆
          ({k | ¬ (k : ℕ) < n'} : Finset (Fin n)) := by
        intro k hk
        refine mem_filter.2 ⟨mem_univ k, fun hkn ↦ (mem_filter.1 hk).2 ?_⟩
        simp only [hg, hf, dite_eq_left hkn, hfind _ _ h]
        rfl
      have hcard : #{k : Fin n | ¬ (k : ℕ) < n'} = n - n' := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (p := fun k : Fin n ↦ (k : ℕ) < n')
        rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hn] at h1
        omega
      have h2 : ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) ≤ n - n' := by
        rw [← Nat.cast_sub hn, ← hcard]
        exact_mod_cast card_le_card hsub
      simp only [hbad, h, not_true_eq_false, ite_false, zero_add]
      exact div_le_div_of_nonneg_right h2 hnR.le
    · have h2 : ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) ≤ n := by
        have := card_le_univ ({k | g xy.2 (f xy) k ≠ xy.1 k} : Finset (Fin n))
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      simp only [hbad, h, not_false_eq_true, ite_true]
      have := (div_le_one hnR).2 h2
      linarith
  calc _ ≤ ∑ xy, K.pairLaw ν n xy *
        (bad (fun i ↦ xy.1 (Fin.castLE hn i), fun i ↦ xy.2 (Fin.castLE hn i)) + (n - n') / n) := by
        refine sum_le_sum fun xy _ ↦ ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hcount xy) (hp.1 xy)
    _ = ∑ xy, K.pairLaw ν n' xy * bad xy + (n - n') / n := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
        rw [K.sum_pairLaw_mul_castLE ν hn bad]
    _ = _ := by simp only [hbad, mul_ite, mul_one, mul_zero, sum_filter]

/-- **Correction of the errors.** Let the pairs (input, output) be the letters of a hidden Markov
kernel, from a law `ν₀` with one reachable closed class of states, and let the equivocation of the
inputs when the outputs are known tend to `H` per symbol. Let `N n` signals be available for `n`
symbols, with `log (N n) / n → C'`, `0 < C'` and `H ≤ C'`. For every `ε > 0` and every long enough
`n` there is a correction scheme that leaves a frequency of errors below `ε`: the correction message
is the number of the first `(1 - θ) n` inputs in the fan of the reasonable causes of their
outputs. -/
theorem eventually_exists_correction {ν₀ : Z → ℝ} (hν₀ : (∀ z, 0 ≤ ν₀ z) ∧ ∑ z, ν₀ z = 1)
    (hone : MarkovChain.HasOneReachableClass K.stateMatrix ν₀) {H C' : ℝ}
    (hH : Tendsto (fun N : ℕ ↦ condEntropy (swapDist (K.pairLaw ν₀ N)) / N) atTop (𝓝 H))
    (N : ℕ → ℕ) (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C')) (hC' : H ≤ C')
    (hC'pos : 0 < C') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X),
      ∑ xy, K.pairLaw ν₀ n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n < ε := by
  classical
  obtain ⟨π, hπ, huniq⟩ := hone
  obtain ⟨z₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hν₀.2.trans_ne one_ne_zero)
  have hXY := K.nonempty_letters z₁
  have hX : Nonempty X := hXY.map Prod.fst
  have hY : Nonempty Y := hXY.map Prod.snd
  obtain ⟨Hx, Hy, Hxy, hAEP⟩ := K.exists_isEquipartitioned_pairLaw hπ.1
  obtain ⟨hE1, hE2, hE3, -, hlim⟩ := hAEP _ hν₀ huniq
  have hHeq : H = Hxy - Hy := tendsto_nhds_unique hH hlim
  set J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ := fun N ↦ K.pairLaw ν₀ N with hJ
  have hJ₀ : ∀ N xy, 0 ≤ J N xy := fun N ↦ (K.pairLaw_isProb hν₀ N).1
  -- the fraction `θ` of the symbols that are left as they are, and the width `δ` of the fans
  set θ := min (1 / 2) (ε / 2) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθε : θ ≤ ε / 2 := min_le_right _ _
  set δ := θ * C' / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set ζ : ℕ → ℝ := fun N ↦ ∑ xy with xy.1 ∉ causeFan J Hx Hy Hxy δ N xy.2, J N xy with hζ
  have hζ0 : Tendsto ζ atTop (𝓝 0) := (tendsto_sum_notMem_causeFan hJ₀ hE1 hE2 hE3 hδ0).congr
    fun N ↦ sum_congr (by ext xy; simp only [mem_filter]) fun _ _ ↦ rfl
  -- the number of symbols corrected
  have h1θ : 0 < 1 - θ := by linarith
  have hκ : Tendsto (fun n : ℕ ↦ ⌊(1 - θ) * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h1θ)
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsmall : Tendsto (fun n : ℕ ↦ ζ ⌊(1 - θ) * n⌋₊ + 1 / n) atTop (𝓝 0) := by
    simpa using (hζ0.comp hκ).add hinv
  have hrate : C' - θ * C' / 2 < C' := by
    have : 0 < θ * C' := mul_pos hθ0 hC'pos
    linarith
  filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hε)),
    hN.eventually (lt_mem_nhds hrate), eventually_gt_atTop 0,
    hκ.eventually (eventually_gt_atTop 0)] with n hn hNn hn0 hn'0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hfl : (⌊(1 - θ) * n⌋₊ : ℝ) ≤ (1 - θ) * n := Nat.floor_le (by positivity)
  have hfl' : (1 - θ) * n - 1 < ⌊(1 - θ) * n⌋₊ := Nat.sub_one_lt_floor _
  have hle : ⌊(1 - θ) * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left hnR.le (by linarith))
  generalize ⌊(1 - θ) * (n : ℝ)⌋₊ = n' at hn hn'0 hfl hfl' hle
  -- the signals are as many as the members of a fan
  rw [lt_div_iff₀ hnR] at hNn
  have hrate0 : 0 ≤ C' - θ * C' / 2 := by nlinarith
  have hNpos : (0 : ℝ) < N n := by
    rcases (Nat.cast_nonneg (α := ℝ) (N n)).eq_or_lt with h | h
    · rw [← h, Real.log_zero] at hNn
      exact absurd hNn (not_lt.2 (by positivity))
    · exact h
  have hfan : ∀ y, #(causeFan J Hx Hy Hxy δ n' y) ≤ N n := fun y ↦ by
    have h1 := card_causeFan_le (Hx := Hx) (Hy := Hy) (Hxy := Hxy) (δ := δ) (hJ₀ n') hn'0 y
    have h2 : n' * (Hxy - Hy + 2 * δ) ≤ (C' - θ * C' / 2) * n := by
      have h3 : Hxy - Hy + 2 * δ ≤ C' + 2 * δ := by linarith
      calc n' * (Hxy - Hy + 2 * δ) ≤ n' * (C' + 2 * δ) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ ≤ (1 - θ) * n * (C' + 2 * δ) := mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = ((1 - θ) * (C' + θ * C' / 2)) * n := by rw [hδ]; ring
        _ ≤ (C' - θ * C' / 2) * n := by
            refine mul_le_mul_of_nonneg_right ?_ hnR.le
            nlinarith [mul_nonneg (mul_nonneg hθ0.le hθ0.le) hC'pos.le]
    have h4 : Real.exp (n' * (Hxy - Hy + 2 * δ)) ≤ N n := by
      rw [← Real.exp_log hNpos]
      exact Real.exp_le_exp.2 (h2.trans hNn.le)
    exact_mod_cast h1.trans h4
  obtain ⟨f, g, hfg⟩ := K.exists_correction_le hν₀ hle hn0 (by exact_mod_cast hNpos)
    (causeFan J Hx Hy Hxy δ n') hfan
  refine ⟨f, g, hfg.trans_lt ?_⟩
  have hrest : ((n : ℝ) - n') / n ≤ θ + 1 / n := by
    rw [div_le_iff₀ hnR, add_mul, one_div, inv_mul_cancel₀ hnR.ne']
    linarith
  change ζ n' + ((n : ℝ) - n') / n < ε
  linarith

end HMMKernel

end InformationTheory
