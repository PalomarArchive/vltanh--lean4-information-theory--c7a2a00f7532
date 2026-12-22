module

public import InformationTheory.Channels.CodingFans
public import InformationTheory.Channels.CodingRandomCodebook
public import InformationTheory.Channels.HiddenMarkovAEP
public import InformationTheory.Channels.Indecomposable
public import InformationTheory.Sources.Equipartition

/-! # Codebooks good from finitely many starting pairs

A hidden Markov source of letters `K`, with states `V`, feeds a finite-state channel with states
`Q`. The pairs of states (state of the source, state of the channel) form a finite chain. Let `𝓡` be
a finite set of pairs such that every stationary law carried by the states reachable from `𝓡` is
`π`, and let the rate of transmission from `π` tend to `I`.

Messages of `κ n` letters of a finite-state source of entropy `H` per letter are to be sent over `n`
symbols of the channel, with `κ n (H + δ) ≤ n (I - 4δ)`. The receiver does not know the pair in
which the block starts: its fans are the reasonable causes for the law of the inputs and the outputs
from the uniform law on `𝓡`, which bounds the laws from each pair of `𝓡` up to the factor `#𝓡`. For
every state `v` of `K` the messages are associated at random with inputs that `K` can emit from `v`,
each input with the state `v'` in which its path ends. They are equally likely members of a group of
high probability, as in Shannon (1948, p. 412); the group leaves out the inputs whose output is
outside its fan with a probability that is not small, since the total probability of such cases is
small, and not their probability for each input. So the error, averaged over the codebooks, is small
from every pair of `𝓡` and every state of the source of messages, and one choice of the codebooks is
good for all of them (`FiniteStateChannel.eventually_exists_codebooks`).

Shannon (1948, pp. 411-413) considers the sequences of one long duration `T`, and does not say in
which state the channel starts, nor what happens in the next period. The codebooks depend on a state
so that they can be used block after block: the next block is sent with the codebook of the state in
which the path of the block ends.

## Main results

* `HMMKernel.exists_isEquipartitioned_pairLaw`
* `FiniteStateChannel.exists_codebooks_error_le`, `FiniteStateChannel.eventually_exists_codebooks`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace HMMKernel

/-- A kernel with a state emits some letter. -/
theorem nonempty_letters {V L : Type*} [Fintype V] [Fintype L] (K : HMMKernel V L) (v : V) :
    Nonempty L := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using K.sum_prob v

section Pair

variable {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq Z] [DecidableEq X]
  [DecidableEq Y] [Nonempty X] [Nonempty Y] (K : HMMKernel Z (X × Y)) {π : Z → ℝ}

/-- **Inputs, outputs and pairs are equipartitioned**, at entropies that depend only on the
stationary law `π`, from every law `ν₀` such that every stationary law carried by the states
reachable from `ν₀` is `π`. Their combinations are the limits of the rate of transmission and of the
equivocation from `ν₀`. -/
theorem exists_isEquipartitioned_pairLaw (hπ : MarkovChain.IsStationary K.stateMatrix π) :
    ∃ Hx Hy Hxy : ℝ, ∀ ν₀ : Z → ℝ, ((∀ z, 0 ≤ ν₀ z) ∧ ∑ z, ν₀ z = 1) →
      (∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
        (∀ z, 0 < ν z → ∃ z₀ t, 0 < ν₀ z₀ ∧ 0 < (K.stateMatrix ^ t) z₀ z) → ν = π) →
      IsEquipartitioned (fun N ↦ marginalFst (K.pairLaw ν₀ N)) Hx ∧
      IsEquipartitioned (fun N ↦ marginalSnd (K.pairLaw ν₀ N)) Hy ∧
      IsEquipartitioned (jointWordLaw fun N ↦ K.pairLaw ν₀ N) Hxy ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (K.pairLaw ν₀ N) / N) atTop (𝓝 (Hx + Hy - Hxy)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (K.pairLaw ν₀ N)) / N) atTop
        (𝓝 (Hxy - Hy)) := by
  have hπx : MarkovChain.IsStationary (K.map Prod.fst).stateMatrix π := by
    rw [K.stateMatrix_map]; exact hπ
  have hπy : MarkovChain.IsStationary (K.map Prod.snd).stateMatrix π := by
    rw [K.stateMatrix_map]; exact hπ
  obtain ⟨Hx, -, hHx⟩ := ((K.map Prod.fst).isStationaryLaw_law hπx).exists_tendsto
  obtain ⟨Hy, -, hHy⟩ := ((K.map Prod.snd).isStationaryLaw_law hπy).exists_tendsto
  obtain ⟨Hxy, -, hHxy⟩ := (K.isStationaryLaw_law hπ).exists_tendsto
  refine ⟨Hx, Hy, Hxy, fun ν₀ hν₀ hone ↦ ?_⟩
  have hx1 : ∀ N, marginalFst (K.pairLaw ν₀ N) = (K.map Prod.fst).law ν₀ N :=
    fun N ↦ K.marginalFst_pairLaw ν₀ N
  have hy1 : ∀ N, marginalSnd (K.pairLaw ν₀ N) = (K.map Prod.snd).law ν₀ N :=
    fun N ↦ K.marginalSnd_pairLaw ν₀ N
  have honex : ∀ ν, MarkovChain.IsStationary (K.map Prod.fst).stateMatrix ν ∧
      (∀ z, 0 < ν z → ∃ z₀ t, 0 < ν₀ z₀ ∧ 0 < ((K.map Prod.fst).stateMatrix ^ t) z₀ z) →
        ν = π := by
    rw [K.stateMatrix_map]; exact hone
  have honey : ∀ ν, MarkovChain.IsStationary (K.map Prod.snd).stateMatrix ν ∧
      (∀ z, 0 < ν z → ∃ z₀ t, 0 < ν₀ z₀ ∧ 0 < ((K.map Prod.snd).stateMatrix ^ t) z₀ z) →
        ν = π := by
    rw [K.stateMatrix_map]; exact hone
  have hces := K.tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ hone ν ⟨h1, h2⟩
  have lx := (K.map Prod.fst).tendsto_entropy_law_of_cesaro hν₀ hπx (φ := id)
    ((K.map Prod.fst).tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ honex ν ⟨h1, h2⟩) hHx
  have ly := (K.map Prod.snd).tendsto_entropy_law_of_cesaro hν₀ hπy (φ := id)
    ((K.map Prod.snd).tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ honey ν ⟨h1, h2⟩) hHy
  have lxy := K.tendsto_entropy_law_of_cesaro hν₀ hπ (φ := id) hces hHxy
  have hmi : ∀ N : ℕ, mutualInfo (K.pairLaw ν₀ N) / N =
      entropy ((K.map Prod.fst).law ν₀ N) / N + entropy ((K.map Prod.snd).law ν₀ N) / N -
        entropy (K.law ν₀ N) / N := fun N ↦ by
    rw [mutualInfo_eq_entropy_add (K.pairLaw_isProb hν₀ N).1, hx1, hy1, entropy_pairLaw]
    ring
  have hce : ∀ N : ℕ, condEntropy (swapDist (K.pairLaw ν₀ N)) / N =
      entropy (K.law ν₀ N) / N - entropy ((K.map Prod.snd).law ν₀ N) / N := fun N ↦ by
    have h1 : condEntropy (swapDist (K.pairLaw ν₀ N)) =
        entropy (marginalFst (K.pairLaw ν₀ N)) - mutualInfo (K.pairLaw ν₀ N) := by
      rw [mutualInfo]; ring
    rw [h1, mutualInfo_eq_entropy_add (K.pairLaw_isProb hν₀ N).1, hy1, entropy_pairLaw]
    ring
  refine ⟨?_, ?_, K.isEquipartitioned_law hν₀ hπ hone hHxy, ?_, ?_⟩
  · simp only [hx1]
    exact (K.map Prod.fst).isEquipartitioned_law hν₀ hπx honex hHx
  · simp only [hy1]
    exact (K.map Prod.snd).isEquipartitioned_law hν₀ hπy honey hHy
  · simp only [hmi]
    exact (lx.add ly).sub lxy
  · simp only [hce]
    exact lxy.sub ly

end Pair

end HMMKernel

namespace FiniteStateChannel

variable {V Q X Y : Type*} [Fintype V] [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq V]
  [DecidableEq Q]

/-- The law from a pair of `𝓡` is at most `#𝓡` times the law from the uniform law on `𝓡`. -/
private theorem emitFrom_feedKernel_le (ch : FiniteStateChannel Q X Y) (K : HMMKernel V X)
    {𝓡 : Finset (V × Q)} {z : V × Q} (hz : z ∈ 𝓡) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    K.emitFrom z.1 (List.ofFn x) * ch.blockProb z.2 x y ≤
      #𝓡 * (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n (x, y) := by
  have hpos : (0 : ℝ) < #𝓡 := by exact_mod_cast card_pos.2 ⟨z, hz⟩
  have h1 : uniformLaw 𝓡 z * (ch.feedKernel K).emitFrom z (List.ofFn fun k ↦ (x k, y k)) ≤
      (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n (x, y) :=
    single_le_sum (f := fun z ↦ uniformLaw 𝓡 z *
      (ch.feedKernel K).emitFrom z (List.ofFn fun k ↦ (x k, y k)))
      (fun z' _ ↦ mul_nonneg ((uniformLaw_isProb ⟨z, hz⟩).1 z')
        ((ch.feedKernel K).emitFrom_nonneg _ _)) (mem_univ z)
  rw [uniformLaw, ite_eq_left hz, inv_mul_le_iff₀ hpos, feedKernel_emitFrom] at h1
  exact h1

/-- The probability of an input from the first component of a pair of `𝓡`. -/
private theorem emitFrom_le_marginalFst (ch : FiniteStateChannel Q X Y) (K : HMMKernel V X)
    {𝓡 : Finset (V × Q)} {z : V × Q} (hz : z ∈ 𝓡) {n : ℕ} (x : Fin n → X) :
    K.emitFrom z.1 (List.ofFn x) ≤
      #𝓡 * marginalFst ((ch.feedKernel K).pairLaw (uniformLaw 𝓡) n) x := by
  calc K.emitFrom z.1 (List.ofFn x) = ∑ y, K.emitFrom z.1 (List.ofFn x) * ch.blockProb z.2 x y := by
        rw [← mul_sum, ch.sum_blockProb, mul_one]
    _ ≤ ∑ y, #𝓡 * (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n (x, y) :=
        sum_le_sum fun y _ ↦ ch.emitFrom_feedKernel_le K hz x y
    _ = _ := by rw [← mul_sum]; rfl

/-- The probability of the cases outside the fans, from a pair of `𝓡`. -/
private theorem sum_notMem_fan_le [DecidableEq X] (ch : FiniteStateChannel Q X Y)
    (K : HMMKernel V X)
    {𝓡 : Finset (V × Q)} {z : V × Q} (hz : z ∈ 𝓡) {n : ℕ}
    (F : (Fin n → Y) → Finset (Fin n → X)) :
    ∑ u : (Fin n → X) × V, K.emitTo z.1 (List.ofFn u.1) u.2 *
        ∑ y with u ∉ F y ×ˢ univ, ch.blockProb z.2 u.1 y ≤
      #𝓡 * ∑ xy with xy.1 ∉ F xy.2, (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n xy := by
  calc _ = ∑ x : Fin n → X, ∑ y, if x ∉ F y then
        K.emitFrom z.1 (List.ofFn x) * ch.blockProb z.2 x y else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        have h2 : ∀ v' : V, ∑ y with (x, v') ∉ F y ×ˢ univ, ch.blockProb z.2 x y =
            ∑ y with x ∉ F y, ch.blockProb z.2 x y := fun v' ↦
          sum_congr (by ext y; simp) fun _ _ ↦ rfl
        simp only [h2, ← sum_mul, ← K.emitFrom_eq_sum_emitTo]
        rw [mul_sum, sum_filter]
    _ ≤ ∑ x : Fin n → X, ∑ y, if x ∉ F y then
          #𝓡 * (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n (x, y) else 0 :=
        sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ by
          split_ifs
          · exact le_rfl
          · exact ch.emitFrom_feedKernel_le K hz x y
    _ = _ := by rw [mul_sum, sum_filter, Fintype.sum_prod_type]

/-- **Codebooks for a set of starting pairs.** Let the pair of states start with the uniform law on
`𝓡`. Let `T` be a set of inputs of probability at least `1 - θ`, each of its members of probability
at most `a`; let `F y`, the reasonable causes of the output `y`, have at most `M` members; and let
`ζ` be at least `#𝓡² |S|` times the probability that the input is not among the causes of its
output. Then there are, for each state `v` of `K` and each message `w`, an input `enc v w` with the
end of a path of `K` that emits it from `v`, and a receiver `dec`, whose probability of error is
bounded from every pair of `𝓡` and for every law `q t` of the messages in a finite family. For each
`v` the inputs are chosen equally likely in a group: the paths of positive probability from `v` that
emit a member of `T`, without those whose output is outside its fan with a probability above
`√ζ`. -/
theorem exists_codebooks_error_le [DecidableEq X] (ch : FiniteStateChannel Q X Y)
    (K : HMMKernel V X) {𝓡 : Finset (V × Q)} (h𝓡 : 𝓡.Nonempty) {n : ℕ}
    (F : (Fin n → Y) → Finset (Fin n → X)) (T : Finset (Fin n → X)) {a M θ ζ : ℝ}
    (hTa : ∀ x ∈ T, marginalFst ((ch.feedKernel K).pairLaw (uniformLaw 𝓡) n) x ≤ a)
    (hF : ∀ y, #(F y) ≤ M)
    (hθ : ∑ x with x ∉ T, marginalFst ((ch.feedKernel K).pairLaw (uniformLaw 𝓡) n) x ≤ θ)
    {W S : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype S] (B : Finset W)
    {q : S → W → ℝ} (hq₀ : ∀ t w, 0 ≤ q t w) (hq : ∀ t, ∑ w, q t w = 1)
    (hζ : #𝓡 * Fintype.card S * (#𝓡 * ∑ xy with xy.1 ∉ F xy.2,
      (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n xy) ≤ ζ)
    (hθζ : #𝓡 * θ + √ζ ≤ 1 / 2) :
    ∃ (enc : V → W → (Fin n → X) × V) (dec : (Fin n → Y) → W),
      (∀ z ∈ 𝓡, ∀ w, 0 < K.emitTo z.1 (List.ofFn (enc z.1 w).1) (enc z.1 w).2) ∧
      ∀ z ∈ 𝓡, ∀ t, ∑ w, q t w * ∑ y, ch.blockProb z.2 (enc z.1 w).1 y *
          (if dec y = w then 0 else 1) ≤
        #𝓡 * ∑ t, (∑ w with w ∉ B, q t w + √ζ +
          Fintype.card V * #B * (2 * (#𝓡 * a) * (M * Fintype.card V))) := by
  classical
  set J := (ch.feedKernel K).pairLaw (uniformLaw 𝓡) n with hJ
  have hJ₀ : ∀ xy, 0 ≤ J xy := ((ch.feedKernel K).pairLaw_isProb (uniformLaw_isProb h𝓡) n).1
  have hR0 : (0 : ℝ) ≤ #𝓡 := Nat.cast_nonneg _
  -- the inputs with the ends of their paths, from the first components of the pairs of `𝓡`
  let p : {v : V // ∃ α, (v, α) ∈ 𝓡} → (Fin n → X) × V → ℝ :=
    fun i u ↦ K.emitTo i.1 (List.ofFn u.1) u.2
  have hp₀ : ∀ i u, 0 ≤ p i u := fun i u ↦ K.emitTo_nonneg _ _ _
  have hpx : ∀ i x, ∑ v', p i (x, v') = K.emitFrom i.1 (List.ofFn x) := fun i x ↦ by
    change ∑ v', K.emitTo i.1 (List.ofFn x) v' = _
    rw [K.emitFrom_eq_sum_emitTo]
  have hTa' : ∀ i, ∀ u ∈ T ×ˢ (univ : Finset V), p i u ≤ #𝓡 * a := fun i u hu ↦ by
    obtain ⟨α, hα⟩ := i.2
    have h1 : p i u ≤ K.emitFrom i.1 (List.ofFn u.1) := by
      rw [← hpx i u.1]
      exact single_le_sum (f := fun v' ↦ p i (u.1, v')) (fun _ _ ↦ hp₀ _ _) (mem_univ u.2)
    exact h1.trans ((ch.emitFrom_le_marginalFst K hα u.1).trans
      (mul_le_mul_of_nonneg_left (hTa _ (mem_product.1 hu).1) hR0))
  have hTp : ∀ i, 1 / 2 + √ζ ≤ ∑ u ∈ T ×ˢ (univ : Finset V), p i u := fun i ↦ by
    obtain ⟨α, hα⟩ := i.2
    rw [sum_product]
    simp only [hpx]
    have h1 : ∑ x with x ∉ T, K.emitFrom i.1 (List.ofFn x) ≤ #𝓡 * θ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hθ hR0)
      rw [mul_sum]
      exact sum_le_sum fun x _ ↦ ch.emitFrom_le_marginalFst K hα x
    have h2 := sum_filter_add_sum_filter_not univ (fun x ↦ x ∈ T)
      fun x : Fin n → X ↦ K.emitFrom i.1 (List.ofFn x)
    rw [K.sum_emitFrom, filter_mem_eq_inter, univ_inter] at h2
    linarith
  have hFc : ∀ y, (#(F y ×ˢ (univ : Finset V)) : ℝ) ≤ M * Fintype.card V := fun y ↦ by
    rw [card_product, Nat.cast_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (hF y) (Nat.cast_nonneg _)
  -- the situations: a pair of `𝓡` and a law of the messages
  let σ : 𝓡 × S → {v : V // ∃ α, (v, α) ∈ 𝓡} := fun z ↦ ⟨z.1.1.1, z.1.1.2, z.1.2⟩
  have hζi : ∀ i, ∑ u, p i u * ∑ z with σ z = i, ∑ y with u ∉ F y ×ˢ (univ : Finset V),
      ch.blockProb z.1.1.2 u.1 y ≤ ζ := fun i ↦ by
    refine le_trans ?_ hζ
    simp only [mul_sum (s := univ.filter fun z ↦ σ z = i)]
    rw [sum_comm]
    have hb : 0 ≤ #𝓡 * ∑ xy with xy.1 ∉ F xy.2, J xy :=
      mul_nonneg hR0 (sum_nonneg fun _ _ ↦ hJ₀ _)
    calc _ ≤ ∑ z with σ z = i, #𝓡 * ∑ xy with xy.1 ∉ F xy.2, J xy := sum_le_sum fun z hz ↦ by
          obtain rfl : i = σ z := (mem_filter.1 hz).2.symm
          refine le_trans (le_of_eq ?_) (ch.sum_notMem_fan_le K z.1.2 F)
          refine sum_congr rfl fun u _ ↦ congrArg₂ _ rfl (sum_congr ?_ fun _ _ ↦ rfl)
          ext y; simp only [mem_filter]
      _ ≤ ∑ _z : 𝓡 × S, #𝓡 * ∑ xy with xy.1 ∉ F xy.2, J xy :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hb
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  obtain ⟨c, g, hc, hcg⟩ := exists_codebook_groupError_le hp₀ (fun y ↦ F y ×ˢ (univ : Finset V)) B
    σ (q := fun z ↦ q z.2) (fun z ↦ hq₀ z.2) (fun z ↦ hq z.2)
    (K := fun z u y ↦ ch.blockProb z.1.1.2 u.1 y) (fun z u y ↦ ch.blockProb_nonneg _ _ _)
    (fun z u ↦ ch.sum_blockProb _ _) (fun _ ↦ T ×ˢ (univ : Finset V)) hTa' hFc
    (fun i ↦ by convert hζi i) hTp
  obtain ⟨z₁, hz₁⟩ := h𝓡
  let enc : V → W → (Fin n → X) × V := fun v w ↦
    if h : ∃ α, (v, α) ∈ 𝓡 then c (⟨v, h⟩, w) else c (⟨z₁.1, z₁.2, hz₁⟩, w)
  have henc' : ∀ z (hz : z ∈ 𝓡) w, enc z.1 w = c (⟨z.1, z.2, hz⟩, w) := fun z hz w ↦
    dite_eq_left ⟨z.2, hz⟩
  refine ⟨enc, g, fun z hz w ↦ by rw [henc' z hz]; exact (hc (⟨z.1, z.2, hz⟩, w)).2,
    fun z hz t ↦ ?_⟩
  have h1 := hcg (⟨z, hz⟩, t)
  simp only [henc' z hz]
  refine (le_trans (le_of_eq ?_) h1).trans ?_
  · exact sum_congr rfl fun w _ ↦ congrArg₂ _ rfl (sum_congr rfl fun y _ ↦ by congr)
  have hcardI : (Fintype.card {v : V // ∃ α, (v, α) ∈ 𝓡} : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_subtype_le _
  have haM : 0 ≤ 2 * (#𝓡 * a) * (M * Fintype.card V) := by
    obtain ⟨y⟩ : Nonempty (Fin n → Y) := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using ch.sum_blockProb z₁.2 (c (⟨z₁.1, z₁.2, hz₁⟩, Classical.arbitrary W)).1
    have h2 := hTa' ⟨z₁.1, z₁.2, hz₁⟩ _ (hc (⟨z₁.1, z₁.2, hz₁⟩, Classical.arbitrary W)).1
    exact mul_nonneg (mul_nonneg two_pos.le ((hp₀ _ _).trans h2))
      ((Nat.cast_nonneg _).trans (hFc y))
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _z : 𝓡, ∑ t, (∑ w with w ∉ B, q t w + √ζ +
        Fintype.card V * #B * (2 * (#𝓡 * a) * (M * Fintype.card V))) := by
        refine sum_le_sum fun z _ ↦ sum_le_sum fun t _ ↦ add_le_add (add_le_add ?_ le_rfl) ?_
        · exact le_of_eq (sum_congr (by ext w; simp only [mem_filter]) fun _ _ ↦ rfl)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcardI (Nat.cast_nonneg _)) haM
    _ = _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- **Codebooks of a rate below the rate of transmission.** Let a law `ν₀` of the pair of states
have one reachable closed class and a rate of transmission that tends to `I`, and let the stationary
laws carried by the states reachable from the finite set `𝓡` be carried by the states reachable from
`ν₀`. Let `F` be a finite-state source of messages, with an irreducible chain of states and the
entropy `H` per letter, and let `κ n` letters of `F` be sent over `n` symbols, with `κ n → ∞` and
`κ n (H + δ) ≤ n (I - 4δ)`. For every `η > 0` and every long enough `n` there are codebooks `enc v`
for the states `v` of `K` and a receiver `dec` whose probability of error is at most `η` from every
pair of `𝓡` and every state of `F`. Each input `enc v w` comes with the end of a path of `K` that
emits it from `v`. -/
theorem eventually_exists_codebooks [DecidableEq X] [DecidableEq Y] (ch : FiniteStateChannel Q X Y)
    (K : HMMKernel V X) {ν₀ : V × Q → ℝ} (hν₀ : (∀ z, 0 ≤ ν₀ z) ∧ ∑ z, ν₀ z = 1)
    (hone : MarkovChain.HasOneReachableClass (ch.feedKernel K).stateMatrix ν₀) {I : ℝ}
    (hI : Tendsto (fun N : ℕ ↦ mutualInfo ((ch.feedKernel K).pairLaw ν₀ N) / N) atTop (𝓝 I))
    {𝓡 : Finset (V × Q)} (h𝓡 : 𝓡.Nonempty)
    (hreach : ∀ ν, MarkovChain.IsStationary (ch.feedKernel K).stateMatrix ν →
      (∀ z, 0 < ν z → ∃ z₀ ∈ 𝓡, ∃ t, 0 < ((ch.feedKernel K).stateMatrix ^ t) z₀ z) →
        ∀ z, 0 < ν z → ∃ z₀ t, 0 < ν₀ z₀ ∧ 0 < ((ch.feedKernel K).stateMatrix ^ t) z₀ z)
    {S E A : Type*} [Fintype S] [Fintype E] [Fintype A] [DecidableEq S] [DecidableEq A]
    (F : FiniteStateSource S E A) (hirr : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) (hκI : ∀ᶠ n : ℕ in atTop, κ n * (H + δ) ≤ n * (I - 4 * δ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ (enc : V → (Fin (κ n) → A) → (Fin n → X) × V)
      (dec : (Fin n → Y) → Fin (κ n) → A),
      (∀ z ∈ 𝓡, ∀ w, 0 < K.emitTo z.1 (List.ofFn (enc z.1 w).1) (enc z.1 w).2) ∧
      ∀ z ∈ 𝓡, ∀ s, ∑ w, F.hmmKernel.emitFrom s (List.ofFn w) *
        ∑ y, ch.blockProb z.2 (enc z.1 w).1 y * (if dec y = w then 0 else 1) ≤ η := by
  classical
  obtain ⟨π, hπ, huniq⟩ := hone
  obtain ⟨z₁, hz₁⟩ := h𝓡
  have hXY := (ch.feedKernel K).nonempty_letters z₁
  have hX : Nonempty X := hXY.map Prod.fst
  have hY : Nonempty Y := hXY.map Prod.snd
  obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
  have hA : Nonempty A := F.hmmKernel.nonempty_letters s₁
  -- the laws from the uniform law on `𝓡`
  have hν := uniformLaw_isProb (Z := V × Q) ⟨z₁, hz₁⟩
  obtain ⟨Hx, Hy, Hxy, hAEP⟩ := (ch.feedKernel K).exists_isEquipartitioned_pairLaw hπ.1
  have hIeq : I = Hx + Hy - Hxy := tendsto_nhds_unique hI (hAEP ν₀ hν₀ huniq).2.2.2.1
  obtain ⟨hE1, hE2, hE3, -, -⟩ := hAEP _ hν fun ν hν' ↦ huniq ν ⟨hν'.1, hreach ν hν'.1 fun z hz ↦ by
    obtain ⟨z₀, t, h0, ht⟩ := hν'.2 z hz
    exact ⟨z₀, uniformLaw_pos.1 h0, t, ht⟩⟩
  set J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ :=
    fun N ↦ (ch.feedKernel K).pairLaw (uniformLaw 𝓡) N with hJ
  have hJ₀ : ∀ N xy, 0 ≤ J N xy := fun N ↦ ((ch.feedKernel K).pairLaw_isProb hν N).1
  set ζ : ℕ → ℝ := fun N ↦ ∑ xy with xy.1 ∉ causeFan J Hx Hy Hxy δ N xy.2, J N xy with hζ
  have hζ0 : Tendsto ζ atTop (𝓝 0) := (tendsto_sum_notMem_causeFan hJ₀ hE1 hE2 hE3 hδ).congr
    fun N ↦ sum_congr (by ext xy; simp only [mem_filter]) fun _ _ ↦ rfl
  -- the messages
  have hstoch : F.stateMatrix ∈ Matrix.rowStochastic ℝ S :=
    F.hmmKernel_stateMatrix ▸ F.hmmKernel.stateMatrix_mem_rowStochastic
  have hμpos : ∀ s, 0 < μ s := hμ.pos_of_isIrreducible hstoch hirr
  have hlaw := fun N ↦ F.hmmKernel.law_isProb ⟨hμ.1, hμ.2.1⟩ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  set B : (N : ℕ) → Finset (Fin N → A) :=
    fun N ↦ typicalSet (fun N (w : Fin N → A) ↦ F.letterLaw μ w) H δ N with hB
  set τ : ℕ → ℝ := fun N ↦ ∑ w with w ∉ B N, F.letterLaw μ w with hτ
  have hτ1 : Tendsto τ atTop (𝓝 0) :=
    ((F.isEquipartitioned_letterLaw hirr hμ hH) δ hδ).congr fun N ↦
      sum_congr (by ext w; simp only [mem_filter, hB]) fun _ _ ↦ rfl
  have hτ0 : Tendsto (fun n ↦ τ (κ n)) atTop (𝓝 0) := hτ1.comp hκ
  have hemit : ∀ (N : ℕ) s (w : Fin N → A), F.hmmKernel.emitFrom s (List.ofFn w) ≤
      (μ s)⁻¹ * F.letterLaw μ w := fun N s w ↦ by
    rw [F.letterLaw_eq_law, le_inv_mul_iff₀ (hμpos s)]
    exact single_le_sum (f := fun s ↦ μ s * F.hmmKernel.emitFrom s (List.ofFn w))
      (fun s _ ↦ mul_nonneg (hμ.1 s) (F.hmmKernel.emitFrom_nonneg _ _)) (mem_univ s)
  -- the inputs of high probability
  set T : (N : ℕ) → Finset (Fin N → X) :=
    fun N ↦ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N with hT
  set θ : ℕ → ℝ := fun N ↦ ∑ x with x ∉ T N, marginalFst (J N) x with hθ
  have hθ0 : Tendsto θ atTop (𝓝 0) := (hE1 δ hδ).congr fun N ↦
    sum_congr (by ext w; simp only [mem_filter, hT, hJ]) fun _ _ ↦ rfl
  set ζ' : ℕ → ℝ := fun n ↦ #𝓡 * Fintype.card S * (#𝓡 * ζ n) with hζ'
  have hζ'0 : Tendsto (fun n ↦ √(ζ' n)) atTop (𝓝 0) := by
    have h : Tendsto ζ' atTop (𝓝 (#𝓡 * Fintype.card S * (#𝓡 * 0))) :=
      (hζ0.const_mul _).const_mul _
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h
  have hsmall : ∀ᶠ n in atTop, #𝓡 * θ n + √(ζ' n) < 1 / 2 := by
    have : Tendsto (fun n ↦ #𝓡 * θ n + √(ζ' n)) atTop (𝓝 (#𝓡 * 0 + 0)) :=
      (hθ0.const_mul _).add hζ'0
    exact this.eventually (gt_mem_nhds (by norm_num))
  -- the bound on the error tends to zero
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  set k : ℝ := 2 * #𝓡 * Fintype.card V * Fintype.card V with hk
  have hlim : Tendsto (fun n : ℕ ↦ #𝓡 * ∑ s, ((μ s)⁻¹ * τ (κ n) + √(ζ' n) +
      k * Real.exp (-(n * δ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (#𝓡 : ℝ) * ∑ s, ((μ s)⁻¹ * τ (κ n) + √(ζ' n) +
        k * Real.exp (-(n * δ)))) atTop (𝓝 (#𝓡 * ∑ s : S, ((μ s)⁻¹ * 0 + 0 + k * 0))) :=
      (tendsto_finsetSum _ fun s _ ↦ ((hτ0.const_mul _).add hζ'0).add
        (hexp.const_mul _)).const_mul _
    simpa using h1
  filter_upwards [hlim.eventually (gt_mem_nhds hη), hκI, eventually_gt_atTop 0,
    hκ.eventually (eventually_gt_atTop 0), hsmall] with n hn hκn hn0 hκ0 hsm
  obtain ⟨enc, dec, hpos, herr⟩ := ch.exists_codebooks_error_le K ⟨z₁, hz₁⟩
    (causeFan J Hx Hy Hxy δ n) (T n) (fun x hx ↦ (exp_lt_of_mem_typicalSet hn0 hx).2.le)
    (card_causeFan_le (hJ₀ n) hn0) le_rfl (B (κ n))
    (q := fun (s : S) w ↦ F.hmmKernel.emitFrom s (List.ofFn w))
    (fun s w ↦ F.hmmKernel.emitFrom_nonneg _ _) (fun s ↦ F.hmmKernel.sum_emitFrom s _) le_rfl hsm.le
  refine ⟨enc, dec, hpos, fun z hz s ↦ (herr z hz s).trans (le_trans ?_ hn.le)⟩
  have hBβ : (#(B (κ n)) : ℝ) * Real.exp (-(n * (Hx + Hy - Hxy - 3 * δ))) ≤
      Real.exp (-(n * δ)) := by
    calc _ ≤ Real.exp (κ n * (H + δ)) * Real.exp (-(n * (Hx + Hy - Hxy - 3 * δ))) :=
          mul_le_mul_of_nonneg_right (card_typicalSet_le (hlaw _).1 (hlaw _).2 hκ0)
            (Real.exp_pos _).le
      _ = Real.exp (κ n * (H + δ) - n * (I - 3 * δ)) := by
          rw [← Real.exp_add, hIeq]; congr 1
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) (Nat.cast_nonneg _)
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · rw [hτ, mul_sum]
    exact sum_le_sum fun w _ ↦ hemit _ s w
  · have he : Real.exp (-(n * (Hx - δ))) * Real.exp (n * (Hxy - Hy + 2 * δ)) =
        Real.exp (-(n * (Hx + Hy - Hxy - 3 * δ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = k * (#(B (κ n)) * (Real.exp (-(n * (Hx - δ))) *
          Real.exp (n * (Hxy - Hy + 2 * δ)))) := by rw [hk]; ring
      _ ≤ _ := by
          rw [he]
          exact mul_le_mul_of_nonneg_left hBβ (by positivity)

end FiniteStateChannel

end InformationTheory
