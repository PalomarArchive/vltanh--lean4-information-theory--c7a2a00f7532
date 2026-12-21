module

public import InformationTheory.Coding.BlockCode
public import InformationTheory.Coding.ShannonCode

/-! # The Shannon code sent over a channel with constraints

The binary Shannon code of the blocks of a source, translated into signals of a channel with
constraints, gives block codes whose rates come arbitrarily close to `C / H`. The binary digits are
cut into groups of `k`, the last group being completed by zeros, and the groups are sent one to one
as signals of one common duration that lead from a state of the channel back to it; there are more
than `2 ^ k` of them, of duration at most `(log 2 / C + lam) k`, for large `k`. The mean number of
binary digits per letter tends to the entropy of the source in bits, and the completion costs at
most `k` digits per block (Shannon 1948, the second proof of his fundamental theorem for a noiseless
channel).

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

private theorem prefix_of_flatten_prefix {Q A : Type*} {ch : ConstrainedChannel Q A} {T : ℝ}
    (hT : 0 < T) {L L' : List (List A)} (hL : ∀ w ∈ L, ch.duration w = T)
    (hL' : ∀ w ∈ L', ch.duration w = T) (h : L.flatten <+: L'.flatten) : L <+: L' := by
  induction L generalizing L' with
  | nil => exact List.nil_prefix
  | cons w L ih =>
    have hw : ch.duration w = T := hL w (by simp)
    cases L' with
    | nil =>
      have h1 : w = [] := by
        have := List.prefix_nil.1 h
        rw [List.flatten_cons] at this
        exact (List.append_eq_nil_iff.1 this).1
      rw [h1, ConstrainedChannel.duration_nil] at hw
      linarith
    | cons w' L' =>
      have hw' : ch.duration w' = T := hL' w' (by simp)
      rw [List.flatten_cons, List.flatten_cons] at h
      have h1 : w = w' := ConstrainedChannel.eq_of_prefix_of_duration_eq
        ((List.prefix_append _ _).trans h) (List.prefix_append _ _) (hw.trans hw'.symm)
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

/-- **The Shannon code of a law, sent over a channel.** Let `e` arrange the blocks of positive
probability in order of decreasing probability, and let `φ` be a one-to-one translation of the
groups of `k` binary digits into signals of the duration `T` that lead from the state `q` back to
it. The Shannon code of the blocks, cut into groups of `k` digits and translated by `φ`, is a block
code, and the duration of the codeword of `b` is at most `((1 + log₂ (1 / p b)) / k + 1) T`. -/
theorem exists_shannonBlockCode {p : (Fin N → α) → ℝ} (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) {n : ℕ}
    (e : Fin n ≃ {b // 0 < p b}) (he : Antitone fun s ↦ p (e s)) {k : ℕ} (hk : 0 < k) {q : Q}
    {T : ℝ} (hT : 0 < T) {φ : (Fin k → Bool) → List A} (hφ : Function.Injective φ)
    (hφq : ∀ g, ch.runFrom q (φ g) = some q) (hφT : ∀ g, ch.duration (φ g) = T) :
    ∃ c : ch.BlockCode p, (∀ b, 0 < p b → c.enc b ≠ []) ∧ ∀ s,
      c.enc (e s) = ((digitGroups k (shannonCodeword (fun s ↦ p (e s)) s)).map φ).flatten ∧
        ch.duration (c.enc (e s)) ≤ ((1 + Real.logb 2 (1 / p (e s))) / k + 1) * T := by
  classical
  set P : Fin n → ℝ := fun s ↦ p (e s)
  have hP : ∀ s, 0 < P s := fun s ↦ (e s).2
  have hPsum : ∑ s, P s = 1 := by
    rw [e.sum_comp fun b ↦ p b.1, ← hp.2, ← sum_filter_of_ne (p := fun b ↦ 0 < p b)
      fun b _ h ↦ (hp.1 b).lt_of_ne' h]
    exact (sum_subtype _ (by simp) p).symm
  have hle : ∀ s, P s ≤ 1 := fun s ↦ hPsum ▸ single_le_sum (fun s _ ↦ (hP s).le) (mem_univ s)
  obtain ⟨hinj, hpre⟩ := isPrefixFree_shannonCodeword hP hPsum he
  let tr : List Bool → List A := fun u ↦ ((digitGroups k u).map φ).flatten
  let enc : (Fin N → α) → List A := fun b ↦
    if h : 0 < p b then tr (shannonCodeword P (e.symm ⟨b, h⟩)) else []
  have henc : ∀ s, enc (e s) = tr (shannonCodeword P s) := fun s ↦ by
    simp only [enc, dite_eq_left (e s).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hex : ∀ b, 0 < p b → ∃ s, (e s : Fin N → α) = b := fun b hb ↦
    ⟨e.symm ⟨b, hb⟩, by rw [Equiv.apply_symm_apply]⟩
  have hTmem : ∀ u, ∀ w ∈ (digitGroups k u).map φ, ch.duration w = T := fun u w hw ↦ by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hφT g
  have hrun : ∀ L : List (Fin k → Bool), ch.runFrom q (L.map φ).flatten = some q := by
    intro L
    induction L with
    | nil => rfl
    | cons g L ih =>
      rw [List.map_cons, List.flatten_cons, ch.runFrom_append_of_eq (hφq g), ih]
  have hdur : ∀ L : List (Fin k → Bool), ch.duration (L.map φ).flatten = L.length * T := by
    intro L
    induction L with
    | nil => simp
    | cons g L ih =>
      rw [List.map_cons, List.flatten_cons, duration_append, List.length_cons, ih, hφT]
      push_cast
      ring
  have hlen : ∀ u, ((digitGroups k u).length : ℝ) = (u.length / k : ℕ) + 1 := fun u ↦ by
    simp [digitGroups]
  have hne : ∀ b, 0 < p b → enc b ≠ [] := by
    intro b hb h
    obtain ⟨s, rfl⟩ := hex b hb
    have h1 := congrArg ch.duration ((henc s).symm.trans h)
    rw [hdur, hlen, duration_nil] at h1
    have : 0 < (((shannonCodeword P s).length / k : ℕ) + 1 : ℝ) * T := by positivity
    linarith
  refine ⟨ofPrefixFree p enc q (fun b hb ↦ ?_) hne fun b b' hb hb' h ↦ ?_, hne,
    fun s ↦ ⟨henc s, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hex b hb
    rw [henc]
    exact hrun _
  · obtain ⟨s, rfl⟩ := hex b hb
    obtain ⟨s', rfl⟩ := hex b' hb'
    rw [henc, henc] at h
    have h1 : shannonCodeword P s = shannonCodeword P s' := by
      rcases prefix_or_prefix_of_digitGroups hk hφ
        (prefix_of_flatten_prefix hT (hTmem _) (hTmem _) h) with h | h
      · exact hpre _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h
      · exact (hpre _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h).symm
    rw [hinj h1]
  · change ch.duration (enc (e s)) ≤ _
    rw [henc, hdur, hlen]
    refine mul_le_mul_of_nonneg_right ?_ hT.le
    have h1 : ((shannonCodeword P s).length : ℝ) ≤ 1 + Real.logb 2 (1 / P s) := by
      simpa [shannonCodeword] using (shannonLength_spec (hP s) (hle s)).2.le
    have hk' : (0 : ℝ) < k := by positivity
    calc (((shannonCodeword P s).length / k : ℕ) : ℝ) + 1 ≤
          (shannonCodeword P s).length / k + 1 := by gcongr; exact Nat.cast_div_le
      _ ≤ _ := by gcongr

variable [Fintype Q] [Fintype A] [DecidableEq Q] {S : Type*} [Fintype S] [DecidableEq S]

/-- **The coding theorem for a noiseless channel, by the Shannon code.** For a unifilar source with
stationary law `π` and entropy `H > 0` per letter, and a channel of capacity `C > 0`, the Shannon
codes of long blocks, translated into signals of the channel, reach every rate below `C / H`: for
every `ε > 0` there are a block length `M`, an arrangement `e` of the blocks of positive probability
in order of decreasing probability, and a one-to-one translation `φ` of the groups of `k` binary
digits into signals, such that the code that sends each block as its Shannon codeword, cut into
groups and translated, has a rate at least `C / H - ε`. -/
theorem exists_rate_ge_of_shannonCode (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M n : ℕ) (e : Fin n ≃ {b : Fin M → α // 0 < src.wordProb π b})
      (_ : Antitone fun s ↦ src.wordProb π (e s).1) (k : ℕ) (φ : (Fin k → Bool) → List A)
      (_ : Function.Injective φ) (c : ch.BlockCode fun b : Fin M → α ↦ src.wordProb π b),
      (∀ s, c.enc (e s) = ((digitGroups k
        (shannonCodeword (fun s ↦ src.wordProb π (e s).1) s)).map φ).flatten) ∧
        C / src.entropy π - ε ≤ c.rate := by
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
  obtain ⟨k, ⟨T, F, hTle, hFcard, hF⟩, hk⟩ := (hsig.and (eventually_ge_atTop 1)).exists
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
  have hT : 0 < T := by
    refine duration_pos_of_one_lt_card (fun w hw ↦ (hF w hw).2) ?_
    have h2 : (1 : ℝ) < #F := (Real.one_le_exp (by positivity)).trans_lt hFcard
    exact_mod_cast h2
  set E := Real.log 2 / C + lam
  have hE : 0 < E := by positivity
  -- the bound of the mean duration per letter, and its limit
  have hlim : Tendsto
      (fun N : ℕ ↦ 1 / ((((1 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) * E))
      atTop (𝓝 (1 / (H / Real.log 2 * E))) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((1 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) atTop
        (𝓝 (0 + H / Real.log 2)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add ((src.tendsto_blockEntropy hπ).div_const _)
    rw [zero_add] at h1
    exact tendsto_const_nhds.div (h1.mul_const E) (by positivity)
  obtain ⟨N, hN, hN1⟩ := ((hlim.eventually_const_lt hrate).and (eventually_ge_atTop 1)).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := WordSum.isProb_wordProb src hπ' N
  set p := src.wordProb π (N := N)
  obtain ⟨e, he⟩ := exists_antitone_equiv fun b : {b // 0 < p b} ↦ p b
  obtain ⟨c, hcne, hc⟩ := exists_shannonBlockCode (ch := ch) hp e he hk hT
    (φ := fun g ↦ φ g) (Subtype.val_injective.comp φ.injective) (fun g ↦ (hF _ (φ g).2).1)
    fun g ↦ (hF _ (φ g).2).2
  refine ⟨N, _, e, he, k, fun g ↦ φ g, Subtype.val_injective.comp φ.injective, c,
    fun s ↦ (hc s).1, hN.le.trans ?_⟩
  have hd := c.meanDuration_pos hp hcne
  have hG0 : 0 ≤ src.blockEntropy π N :=
    hH.le.trans (src.entropy_le_blockEntropy hπ hN1)
  have hdur : c.meanDuration ≤
      (((1 + k : ℝ) / N) + src.blockEntropy π N / Real.log 2) * E * N := by
    have h1 : ∀ b, p b * ch.duration (c.enc b) ≤
        p b * ((1 + k) * E) + Real.negMulLog (p b) * (E / Real.log 2) := by
      intro b
      rcases (hp.1 b).eq_or_lt with h0 | h0
      · simp [← h0]
      obtain ⟨s, hs⟩ : ∃ s, (e s : Fin N → α) = b :=
        ⟨e.symm ⟨b, h0⟩, by rw [Equiv.apply_symm_apply]⟩
      have h2 : ch.duration (c.enc b) ≤ ((1 + -Real.log (p b) / Real.log 2) / k + 1) * (E * k) := by
        have h3 := (hc s).2
        rw [hs, Real.logb, one_div, Real.log_inv] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left hTle ?_)
        have h4 : 0 ≤ -Real.log (p b) :=
          neg_nonneg.2 (Real.log_nonpos h0.le
            (hp.2 ▸ single_le_sum (fun b _ ↦ hp.1 b) (mem_univ b)))
        positivity
      refine (mul_le_mul_of_nonneg_left h2 h0.le).trans_eq ?_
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
