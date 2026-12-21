module

public import InformationTheory.Coding.BlockCode
public import InformationTheory.Coding.ShannonCode

/-! # The Shannon code sent over a channel with constraints

The binary Shannon code of the blocks of a source, translated into signals of a channel with
constraints, gives block codes whose rates come arbitrarily close to `C / H`. The binary digits are
cut into groups of `k`, and the groups are sent one to one as signals of a fixed number of symbols
that lead from a state of the channel back to it; there are more than `2 ^ k` of them, of duration
at most `(log 2 / C + lam) k`, for large `k`. The mean number of binary digits per letter tends to
the entropy of the source in bits (Shannon 1948, the second proof of his fundamental theorem for a
noiseless channel).

## Main definitions

* `InformationTheory.digitGroups k u`: the binary digits `u` cut into groups of `k`.

## Main results

* `ConstrainedChannel.BlockCode.exists_shannonBlockCode`: the translated Shannon code of a law, and
  the duration of its codewords.
* `ConstrainedChannel.BlockCode.exists_rate_ge_of_shannonCode`: the rates reached. No irreducibility
  of the source is needed.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- The binary digits `u` cut into `|u| / k + 1` groups of `k` digits, completed by zeros. -/
def digitGroups (k : ℕ) (u : List Bool) : List (Fin k → Bool) :=
  (List.range (u.length / k + 1)).map fun j i ↦ u.getD (j * k + i) false

private theorem prefix_of_flatten_prefix {A : Type*} {n : ℕ} (hn : 0 < n) {L L' : List (List A)}
    (hL : ∀ w ∈ L, w.length = n) (hL' : ∀ w ∈ L', w.length = n) (h : L.flatten <+: L'.flatten) :
    L <+: L' := by
  induction L generalizing L' with
  | nil => exact List.nil_prefix
  | cons w L ih =>
    have hw : w.length = n := hL w (by simp)
    cases L' with
    | nil =>
      have := h.length_le
      simp only [List.flatten_cons, List.length_append, List.flatten_nil, List.length_nil] at this
      omega
    | cons w' L' =>
      have hw' : w'.length = n := hL' w' (by simp)
      rw [List.flatten_cons, List.flatten_cons] at h
      have h1 : w = w' := (List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h)
        (List.prefix_append _ _) (by rw [hw, hw'])).eq_of_length (by rw [hw, hw'])
      subst h1
      rw [List.prefix_append_right_inj] at h
      exact (List.prefix_cons_inj w).2 (ih (fun v hv ↦ hL v (by simp [hv]))
        (fun v hv ↦ hL' v (by simp [hv])) h)

/-- If the groups of `u` begin the groups of `u'`, one of `u`, `u'` is a prefix of the other. -/
private theorem prefix_or_prefix_of_digitGroups {A : Type*} {k : ℕ} (hk : 0 < k)
    {φ : (Fin k → Bool) → List A} (hφ : Function.Injective φ) {u u' : List Bool}
    (h : (digitGroups k u).map φ <+: (digitGroups k u').map φ) : u <+: u' ∨ u' <+: u := by
  have hdig : ∀ t < u.length, u.getD t false = u'.getD t false := by
    intro t ht
    have hj : t / k < u.length / k + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right ht.le)
    have h1 := h.getElem (i := t / k) (by simpa [digitGroups] using hj)
    simp only [digitGroups, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply] at h1
    have h2 := congrFun (hφ h1) ⟨t % k, Nat.mod_lt _ hk⟩
    simpa [Nat.div_add_mod'] using h2
  have hlen : u.length / k ≤ u'.length / k := by
    simpa [digitGroups] using h.length_le
  rcases le_total u.length u'.length with hle | hle
  · left
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simpa using hle) fun t ht ht' ↦ ?_
    have h3 : u[t] = u'[t]'(ht.trans_le hle) := by
      simpa [List.getD, ht, ht.trans_le hle] using hdig t ht
    simpa using h3
  · right
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simpa using hle) fun t ht ht' ↦ ?_
    have h3 : u[t]'(ht.trans_le hle) = u'[t] := by
      simpa [List.getD, ht, ht.trans_le hle] using hdig t (ht.trans_le hle)
    simpa using h3.symm

namespace ConstrainedChannel

namespace BlockCode

variable {Q A : Type*} {ch : ConstrainedChannel Q A} {α : Type*} [Fintype α] {N : ℕ}

/-- **The Shannon code of a law, sent over a channel.** Let `p'` be a law of positive probabilities
on the blocks, and `φ` a one-to-one translation of the groups of `k` binary digits into signals of
`n` symbols, of duration at most `D`, that lead from the state `q` back to it. The Shannon code of
the blocks, cut into groups of `k` digits and translated by `φ`, is a block code, and the duration
of the codeword of `b` is at most `((1 + log₂ (1 / p' b)) / k + 1) D`. -/
theorem exists_shannonBlockCode {p' : (Fin N → α) → ℝ} (hp' : ∀ b, 0 < p' b)
    (hsum : ∑ b, p' b = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {q : Q} {D : ℝ}
    {φ : (Fin k → Bool) → List A} (hφ : Function.Injective φ)
    (hφq : ∀ g, ch.runFrom q (φ g) = some q) (hφn : ∀ g, (φ g).length = n)
    (hφD : ∀ g, ch.duration (φ g) ≤ D) :
    ∃ c : ch.BlockCode α N, (∀ b, c.enc b ≠ []) ∧
      ∀ b, ch.duration (c.enc b) ≤ ((1 + Real.logb 2 (1 / p' b)) / k + 1) * D := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_equiv p'
  have hP : ∀ s, 0 < (p' ∘ e) s := fun s ↦ hp' _
  have hPsum : ∑ s, (p' ∘ e) s = 1 := by rw [← hsum]; exact e.sum_comp p'
  have hle : ∀ b, p' b ≤ 1 := fun b ↦ hsum ▸ single_le_sum (fun b _ ↦ (hp' b).le) (mem_univ b)
  obtain ⟨hinj, hpre⟩ := isPrefixFree_shannonCodeword hP hPsum he
  let u : (Fin N → α) → List Bool := fun b ↦ shannonCodeword (p' ∘ e) (e.symm b)
  let enc : (Fin N → α) → List A := fun b ↦ ((digitGroups k (u b)).map φ).flatten
  have hlen : ∀ b, ∀ w ∈ (digitGroups k (u b)).map φ, w.length = n := fun b w hw ↦ by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hφn g
  have hrun : ∀ L : List (Fin k → Bool), ch.runFrom q (L.map φ).flatten = some q := by
    intro L
    induction L with
    | nil => rfl
    | cons g L ih =>
      rw [List.map_cons, List.flatten_cons, ch.runFrom_append_of_eq (hφq g), ih]
  have hdur : ∀ L : List (Fin k → Bool), ch.duration (L.map φ).flatten ≤ L.length * D := by
    intro L
    induction L with
    | nil => simp
    | cons g L ih =>
      rw [List.map_cons, List.flatten_cons, duration_append, List.length_cons]
      push_cast
      linarith [hφD g]
  have hne : ∀ b, enc b ≠ [] := by
    intro b h
    have h1 : φ (fun i ↦ (u b).getD (0 * k + i) false) ∈ (digitGroups k (u b)).map φ :=
      List.mem_map_of_mem (List.mem_map.2 ⟨0, by simp, rfl⟩)
    have h2 := List.flatten_eq_nil_iff.1 h _ h1
    have h3 := hφn fun i ↦ (u b).getD (0 * k + i) false
    rw [h2] at h3
    simp at h3
    omega
  refine ⟨ofPrefixFree enc q (fun b ↦ hrun _) hne fun b b' h ↦ ?_, hne, fun b ↦ ?_⟩
  · have h1 : u b = u b' := by
      rcases prefix_or_prefix_of_digitGroups hk hφ
        (prefix_of_flatten_prefix hn (hlen b) (hlen b') h) with h | h
      · exact hpre _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h
      · exact (hpre _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h).symm
    exact e.symm.injective (hinj h1)
  · have hD : 0 ≤ D := (ch.duration_nonneg _).trans (hφD fun _ ↦ false)
    refine (hdur (digitGroups k (u b))).trans (mul_le_mul_of_nonneg_right ?_ hD)
    have h1 : ((u b).length : ℝ) ≤ 1 + Real.logb 2 (1 / p' b) := by
      have := (shannonLength_spec (p := p' ∘ e) (s := e.symm b) (hP _)
        (by simpa using hle b)).2.le
      simpa [u, shannonCodeword] using this
    have hk' : (0 : ℝ) < k := by positivity
    calc ((digitGroups k (u b)).length : ℝ) = ((u b).length / k : ℕ) + 1 := by
          simp [digitGroups]
      _ ≤ (u b).length / k + 1 := by gcongr; exact Nat.cast_div_le
      _ ≤ _ := by gcongr

variable [Fintype Q] [Fintype A] [DecidableEq Q] {S : Type*} [Fintype S] [DecidableEq S]

/-- **The coding theorem for a noiseless channel, by the Shannon code.** For a unifilar source with
stationary law `π` and entropy `H > 0` per letter, and a channel of capacity `C > 0`, the Shannon
codes of long blocks, translated into signals of the channel, reach every rate below `C / H`. The
law whose Shannon code is used is the mean of the law of the blocks and of the uniform law, so that
every block has a codeword; this costs one binary digit per block. -/
theorem exists_rate_ge_of_shannonCode (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ch.BlockCode α M), C / src.entropy π - ε ≤ c.rate (src.wordProb π) := by
  classical
  set H := src.entropy π
  have hπ' : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 := ⟨hπ.1, hπ.2.1⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the choice of the margin `lam`
  obtain ⟨lam, hrate, hlam⟩ : ∃ lam : ℝ,
      C / H - ε < 1 / (H / Real.log 2 * (Real.log 2 / C + lam)) ∧ 0 < lam := by
    have h1 : H / Real.log 2 * (Real.log 2 / C + 0) = H / C := by field_simp; ring
    have hcont : ContinuousAt
        (fun lam : ℝ ↦ 1 / (H / Real.log 2 * (Real.log 2 / C + lam))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [h1]
      exact (div_pos hH hCpos).ne'
    have h0 : C / H - ε < 1 / (H / Real.log 2 * (Real.log 2 / C + 0)) := by
      rw [h1, one_div_div]
      linarith
    exact ((hcont.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the signals for the groups of `k` binary digits
  obtain ⟨q, hq⟩ := exists_state_eventually_signals hC hCpos
  obtain ⟨κ, hκ, hsig⟩ := hq (Real.log 2) hl2.le lam hlam
  obtain ⟨k, ⟨n, F, hFcard, hF⟩, hk⟩ := (hsig.and (eventually_ge_atTop 1)).exists
  have hk' : (0 : ℝ) < k := by positivity
  have hcard : Fintype.card (Fin k → Bool) ≤ #F := by
    have h1 : (Fintype.card (Fin k → Bool) : ℝ) ≤ Real.exp ((Real.log 2 + κ) * k) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, add_mul,
        Real.exp_add, mul_comm (Real.log 2), Real.exp_natCast_mul, Nat.cast_ofNat,
        Real.exp_log two_pos]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    exact_mod_cast h1.trans hFcard.le
  obtain ⟨φ⟩ : Nonempty ((Fin k → Bool) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h1 : #F ≤ 1 := card_le_one.2 fun w hw w' hw' ↦ by
      rw [List.eq_nil_of_length_eq_zero ((hF w hw).2.1.trans h0),
        List.eq_nil_of_length_eq_zero ((hF w' hw').2.1.trans h0)]
    have h2 : (1 : ℝ) < #F := (Real.one_le_exp (by positivity)).trans_lt hFcard
    exact absurd (Nat.one_lt_cast.1 h2) (not_lt.2 h1)
  set E := Real.log 2 / C + lam
  have hE : 0 < E := by positivity
  -- the bound of the mean duration per letter, and its limit
  have hlim : Tendsto
      (fun N : ℕ ↦ 1 / ((((2 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) * E))
      atTop (𝓝 (1 / (H / Real.log 2 * E))) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((2 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) atTop
        (𝓝 (0 + H / Real.log 2)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add ((src.tendsto_blockEntropy hπ).div_const _)
    rw [zero_add] at h1
    exact tendsto_const_nhds.div (h1.mul_const E) (by positivity)
  obtain ⟨N, hN, hN1⟩ := ((hlim.eventually_const_lt hrate).and (eventually_ge_atTop 1)).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := WordSum.isProb_wordProb src hπ' N
  set p := src.wordProb π (N := N)
  have hne : Nonempty (Fin N → α) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hp.2
  let m : ℝ := ((Fintype.card (Fin N → α) : ℕ) : ℝ)
  have hm : 0 < m := by
    simp only [m]
    exact_mod_cast Fintype.card_pos
  let p' : (Fin N → α) → ℝ := fun b ↦ (p b + 1 / m) / 2
  have hp' : ∀ b, 0 < p' b := fun b ↦ by
    have := hp.1 b
    positivity
  have hp'sum : ∑ b, p' b = 1 := by
    simp only [p', ← sum_div, sum_add_distrib, hp.2, sum_const, card_univ, nsmul_eq_mul]
    change (1 + m * 1 / m) / 2 = 1
    rw [mul_one, div_self hm.ne']
    norm_num
  obtain ⟨c, hcne, hcdur⟩ := exists_shannonBlockCode (ch := ch) hp' hp'sum hk hn
    (φ := fun g ↦ φ g) (Subtype.val_injective.comp φ.injective) (fun g ↦ (hF _ (φ g).2).1)
    (fun g ↦ (hF _ (φ g).2).2.1) fun g ↦ (hF _ (φ g).2).2.2
  refine ⟨N, c, hN.le.trans ?_⟩
  have hd := c.meanDuration_pos hp hcne
  have hG0 : 0 ≤ src.blockEntropy π N :=
    hH.le.trans (src.entropy_le_blockEntropy hπ hN1)
  have hdur : c.meanDuration p ≤
      (((2 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) * E * N := by
    have h1 : ∀ b, p b * ch.duration (c.enc b) ≤
        p b * ((2 + k) * E) + Real.negMulLog (p b) * (E / Real.log 2) := by
      intro b
      rcases (hp.1 b).eq_or_lt with h0 | h0
      · simp [← h0]
      have h2 : Real.logb 2 (1 / p' b) ≤ 1 + -Real.log (p b) / Real.log 2 := by
        have h3 : Real.logb 2 (1 / p' b) ≤ Real.logb 2 (2 / p b) := by
          refine Real.logb_le_logb_of_le one_lt_two (one_div_pos.2 (hp' b)) ?_
          rw [div_le_div_iff₀ (hp' b) h0]
          simp only [p']
          have : 0 < 1 / m := by positivity
          linarith
        refine h3.trans_eq ?_
        rw [Real.logb, Real.log_div two_ne_zero h0.ne']
        field_simp
        ring
      have h4 := (hcdur b).trans (mul_le_mul_of_nonneg_right (add_le_add_left
        (div_le_div_of_nonneg_right (add_le_add_right h2 1) hk'.le) 1) (by positivity))
      refine (mul_le_mul_of_nonneg_left h4 h0.le).trans_eq ?_
      rw [Real.negMulLog]
      field_simp
      ring
    refine (sum_le_sum fun b _ ↦ h1 b).trans_eq ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hp.2]
    have h2 := WordSum.entropy_wordProb src hπ' N
    rw [entropy] at h2
    rw [h2]
    field_simp
  rw [rate, div_le_div_iff₀ (by positivity) hd]
  linarith

end BlockCode

end ConstrainedChannel

end InformationTheory
