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
* `ConstrainedChannel.BlockCode.exists_rate_ge_of_tendsto_shannonLength`: the rates reached, from
  the mean number of binary digits per letter.
* `ConstrainedChannel.BlockCode.exists_rate_ge_of_shannonCode`: the rates reached, for all families
  of laws of the blocks whose entropy per letter has a positive limit.
* `ConstrainedChannel.BlockCode.exists_forall_meanDuration_le`: one Shannon code that serves many
  laws of the blocks.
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
code, and the duration of a codeword of `m` binary digits is at most `(m / k + 1) T`. -/
theorem exists_shannonBlockCode {p : (Fin N → α) → ℝ} (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) {n : ℕ}
    (e : Fin n ≃ {b // 0 < p b}) (he : Antitone fun s ↦ p (e s)) {k : ℕ} (hk : 0 < k) {q : Q}
    {T : ℝ} (hT : 0 < T) {φ : (Fin k → Bool) → List A} (hφ : Function.Injective φ)
    (hφq : ∀ g, ch.runFrom q (φ g) = some q) (hφT : ∀ g, ch.duration (φ g) = T) :
    ∃ c : ch.BlockCode p, (∀ b, 0 < p b → c.enc b ≠ []) ∧ ∀ s,
      c.enc (e s) = ((digitGroups k (shannonCodeword (fun s ↦ p (e s)) s)).map φ).flatten ∧
        ch.duration (c.enc (e s)) ≤ (shannonLength (fun s ↦ p (e s)) s / k + 1) * T := by
  classical
  set P : Fin n → ℝ := fun s ↦ p (e s)
  have hP : ∀ s, 0 < P s := fun s ↦ (e s).2
  have hPsum : ∑ s, P s = 1 := by
    rw [e.sum_comp fun b ↦ p b.1, ← hp.2, ← sum_filter_of_ne (p := fun b ↦ 0 < p b)
      fun b _ h ↦ (hp.1 b).lt_of_ne' h]
    exact (sum_subtype _ (by simp) p).symm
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
    rw [show (shannonCodeword P s).length = shannonLength P s by simp [shannonCodeword]]
    gcongr
    exact Nat.cast_div_le

variable [Fintype Q] [Fintype A] [DecidableEq Q]

/-- Signals for the groups of `k` binary digits: for a large `k`, the groups are translated one to
one into signals of one duration, at most `(log 2 / C + lam) k`, that lead from a state back to
it. -/
private theorem exists_groupCode {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {lam : ℝ}
    (hlam : 0 < lam) : ∃ (q : Q) (k : ℕ) (T : ℝ) (φ : (Fin k → Bool) → List A), 1 ≤ k ∧ 0 < T ∧
      T ≤ (Real.log 2 / C + lam) * k ∧ Function.Injective φ ∧
        (∀ g, ch.runFrom q (φ g) = some q) ∧ ∀ g, ch.duration (φ g) = T := by
  obtain ⟨q, hq⟩ := exists_state_eventually_signals hC hCpos
  obtain ⟨κ, hκ, hsig⟩ := hq (Real.log 2) (Real.log_pos one_lt_two).le lam hlam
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
    have h2 : (1 : ℝ) < #F :=
      (Real.one_le_exp (mul_nonneg (add_nonneg (Real.log_pos one_lt_two).le hκ.le) hk'.le)).trans_lt
        hFcard
    exact_mod_cast h2
  exact ⟨q, k, T, fun g ↦ φ g, hk, hT, hTle, Subtype.val_injective.comp φ.injective,
    fun g ↦ (hF _ (φ g).2).1, fun g ↦ (hF _ (φ g).2).2⟩

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
/-- The mean duration, under a law `r`, of the codewords of the translated Shannon code of `p`: the
bound of each codeword, averaged. -/
private theorem sum_mul_duration_le {p r : (Fin N → α) → ℝ}
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) (hr : (∀ b, 0 ≤ r b) ∧ ∑ b, r b = 1)
    (hrp : ∀ b, 0 < r b → 0 < p b) {k : ℕ} (hk : 1 ≤ k) {T E : ℝ} (hTle : T ≤ E * k)
    {n : ℕ} (e : Fin n ≃ {b // 0 < p b}) {enc : (Fin N → α) → List A}
    (hc : ∀ s, ch.duration (enc (e s)) ≤ (shannonLength (fun s ↦ p (e s)) s / k + 1) * T) :
    ∑ b, r b * ch.duration (enc b) ≤
      (1 + k) * E + -∑ b, r b * Real.log (p b) * (E / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk' : (0 : ℝ) < k := by positivity
  have h1 : ∀ b, r b * ch.duration (enc b) ≤
      r b * ((1 + k) * E) + -(r b * Real.log (p b) * (E / Real.log 2)) := by
    intro b
    rcases (hr.1 b).eq_or_lt with h0 | h0
    · simp [← h0]
    have hpb := hrp b h0
    obtain ⟨s, hs⟩ : ∃ s, (e s : Fin N → α) = b :=
      ⟨e.symm ⟨b, hpb⟩, by rw [Equiv.apply_symm_apply]⟩
    have h2 : ch.duration (enc b) ≤
        ((1 + -Real.log (p b) / Real.log 2) / k + 1) * (E * k) := by
      have hpb1 : p b ≤ 1 := hp.2 ▸ single_le_sum (fun b _ ↦ hp.1 b) (mem_univ b)
      have h3 : (shannonLength (fun s ↦ p (e s)) s : ℝ) ≤ 1 + -Real.log (p b) / Real.log 2 := by
        have h4 := (shannonLength_spec (p := fun s ↦ p (e s)) (s := s) (e s).2 (hs ▸ hpb1)).2.le
        rwa [hs, Real.logb, one_div, Real.log_inv] at h4
      have h5 := (hc s).trans (mul_le_mul_of_nonneg_left hTle (by positivity))
      have hE : 0 ≤ E * k := nonneg_of_mul_nonneg_right
        ((duration_nonneg _ _).trans h5) (by positivity)
      rw [hs] at h5
      refine h5.trans ?_
      gcongr
    refine (mul_le_mul_of_nonneg_left h2 h0.le).trans_eq ?_
    field_simp
    ring
  refine (sum_le_sum fun b _ ↦ h1 b).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, hr.2, one_mul, sum_neg_distrib]

/-- **The Shannon codes sent over a noiseless channel, at a rate given by their number of binary
digits.** Let `p N` be a law of the blocks of `N` letters, and let `e N` arrange the blocks of
positive probability in order of decreasing probability. If the mean number of binary digits per
letter of their Shannon codes tends to `h > 0`, and the channel has the capacity `C > 0`, then the
Shannon codes of long blocks, translated into signals of the channel, reach every rate below
`C / (h log 2)`: `C / log 2` is the capacity in binary digits. -/
theorem exists_rate_ge_of_tendsto_shannonLength {p : (N : ℕ) → (Fin N → α) → ℝ}
    (hprob : ∀ N, (∀ b, 0 ≤ p N b) ∧ ∑ b, p N b = 1) {n : ℕ → ℕ}
    (e : (N : ℕ) → Fin (n N) ≃ {b : Fin N → α // 0 < p N b})
    (he : ∀ N, Antitone fun s ↦ p N (e N s).1) {h : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦
      (∑ s, (shannonLength (fun s ↦ p N (e N s).1) s : ℝ) * p N (e N s).1) / N) atTop (𝓝 h))
    (hh : 0 < h) {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N k : ℕ) (φ : (Fin k → Bool) → List A) (_ : Function.Injective φ) (c : ch.BlockCode (p N)),
      (∀ s, c.enc (e N s) =
        ((digitGroups k (shannonCodeword (fun s ↦ p N (e N s).1) s)).map φ).flatten) ∧
        C / (h * Real.log 2) - ε ≤ c.rate := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the choice of the margin `lam`
  obtain ⟨lam, hrate, hlam⟩ : ∃ lam : ℝ,
      C / (h * Real.log 2) - ε < 1 / (h * (Real.log 2 / C + lam)) ∧ 0 < lam := by
    have h1 : h * (Real.log 2 / C + 0) = h * Real.log 2 / C := by ring
    have hcont : ContinuousAt (fun lam : ℝ ↦ 1 / (h * (Real.log 2 / C + lam))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [h1]
      positivity
    have h0 : C / (h * Real.log 2) - ε < 1 / (h * (Real.log 2 / C + 0)) := by
      rw [h1, one_div_div]
      linarith
    exact ((hcont.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the signals for the groups of `k` binary digits
  obtain ⟨q, k, T, φ, hk, hT, hTle, hφ, hφq, hφT⟩ := exists_groupCode hC hCpos hlam
  set E := Real.log 2 / C + lam
  have hE : 0 < E := by positivity
  have hk' : (0 : ℝ) < k := by positivity
  set D : ℕ → ℝ := fun N ↦ ∑ s, (shannonLength (fun s ↦ p N (e N s).1) s : ℝ) * p N (e N s).1
  -- the bound of the mean duration per letter, and its limit
  have hlim' : Tendsto (fun N : ℕ ↦ 1 / (((k : ℝ) / N + D N / N) * E)) atTop (𝓝 (1 / (h * E))) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).add hlim
    rw [zero_add] at h1
    exact tendsto_const_nhds.div (h1.mul_const E) (by positivity)
  obtain ⟨N, hN, hN1⟩ := ((hlim'.eventually_const_lt hrate).and (eventually_ge_atTop 1)).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := hprob N
  obtain ⟨c, hcne, hc⟩ := exists_shannonBlockCode (ch := ch) hp (e N) (he N) hk hT hφ hφq hφT
  refine ⟨N, k, φ, hφ, c, fun s ↦ (hc s).1, hN.le.trans ?_⟩
  have hd := c.meanDuration_pos hp hcne
  have hD0 : 0 ≤ D N := sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (e N s).2.le
  have hsum : ∀ f : (Fin N → α) → ℝ, ∑ b, p N b * f b = ∑ s, p N (e N s).1 * f (e N s).1 := by
    intro f
    rw [(e N).sum_comp fun b ↦ p N b.1 * f b.1, ← sum_filter_of_ne (p := fun b ↦ 0 < p N b)
      fun b _ h ↦ (hp.1 b).lt_of_ne' (left_ne_zero_of_mul h)]
    exact sum_subtype _ (by simp) fun b ↦ p N b * f b
  -- the mean duration, from the mean number of binary digits
  have hdur : c.meanDuration ≤ ((k : ℝ) / N + D N / N) * E * N := by
    have h1 : ∑ s, p N (e N s).1 = 1 := by simpa [hp.2] using (hsum fun _ ↦ 1).symm
    calc c.meanDuration = ∑ s, p N (e N s).1 * ch.duration (c.enc (e N s).1) := hsum _
      _ ≤ ∑ s, p N (e N s).1 *
          ((shannonLength (fun s ↦ p N (e N s).1) s / k + 1) * (E * k)) := by
        gcongr with s
        · exact (e N s).2.le
        · exact (hc s).2.trans (mul_le_mul_of_nonneg_left hTle (by positivity))
      _ = ∑ s, ((shannonLength (fun s ↦ p N (e N s).1) s : ℝ) * p N (e N s).1 * E +
          p N (e N s).1 * (k * E)) := by
        refine sum_congr rfl fun s _ ↦ ?_
        field_simp
      _ = ((k : ℝ) / N + D N / N) * E * N := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, h1]
        field_simp
        ring
  rw [rate, div_le_div_iff₀ (by positivity) hd]
  linarith

/-- **The coding theorem for a noiseless channel, by the Shannon code.** Let `p N` be the law of the
blocks of `N` letters, with an entropy per letter that tends to `H > 0`, and let the channel have
the capacity `C > 0`. The Shannon codes of long blocks, translated into signals of the channel,
reach every rate below `C / H`: for every `ε > 0` there are a block length `M`, an arrangement `e`
of the blocks of positive probability in order of decreasing probability, and a one-to-one
translation `φ` of the groups of `k` binary digits into signals, such that the code that sends each
block as its Shannon codeword, cut into groups and translated, has a rate at least `C / H - ε`. Only
the probabilities of the blocks play a part. -/
theorem exists_rate_ge_of_shannonCode {p : (N : ℕ) → (Fin N → α) → ℝ}
    (hprob : ∀ N, (∀ b, 0 ≤ p N b) ∧ ∑ b, p N b = 1) {H : ℝ}
    (hlimH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) (hH : 0 < H)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M n : ℕ) (e : Fin n ≃ {b : Fin M → α // 0 < p M b}) (_ : Antitone fun s ↦ p M (e s).1)
      (k : ℕ) (φ : (Fin k → Bool) → List A) (_ : Function.Injective φ) (c : ch.BlockCode (p M)),
      (∀ s, c.enc (e s) =
        ((digitGroups k (shannonCodeword (fun s ↦ p M (e s).1) s)).map φ).flatten) ∧
        C / H - ε ≤ c.rate := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  choose e he using fun N ↦ exists_antitone_equiv fun b : {b // 0 < p N b} ↦ p N b
  have hG := hlimH.div_const (Real.log 2)
  have hG' := hG.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hG'
  have hlim : Tendsto (fun N : ℕ ↦
      (∑ s, (shannonLength (fun s ↦ p N (e N s).1) s : ℝ) * p N (e N s).1) / N) atTop
      (𝓝 (H / Real.log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hG' (fun N ↦ ?_) fun N ↦ ?_
    · rw [lawBlockEntropy, div_right_comm]
      exact div_le_div_of_nonneg_right (entropy_le_sum_shannonLength_mul (hprob N) (e N)).1
        (Nat.cast_nonneg N)
    · rw [lawBlockEntropy, div_right_comm, ← add_div]
      exact div_le_div_of_nonneg_right (entropy_le_sum_shannonLength_mul (hprob N) (e N)).2.le
        (Nat.cast_nonneg N)
  obtain ⟨N, k, φ, hφ, c, hc, hrate⟩ :=
    exists_rate_ge_of_tendsto_shannonLength hprob e he hlim (div_pos hH hl2) hC hCpos hε
  rw [div_mul_cancel₀ _ hl2.ne'] at hrate
  exact ⟨N, _, e N, he N, k, φ, hφ, c, hc, hrate⟩

/-- **One code for all the laws with the same mean logarithm.** Let `p N` be the law of the blocks
of `N` letters, with an entropy per letter that tends to `H`, and let the channel have a capacity
`C > H`. Then for some `N ≥ 1` the Shannon code of `p N`, translated into signals of the channel,
sends the blocks of `N` letters in a mean time of at most `N`, one unit of time per letter, under
every law `r` of these blocks that charges only blocks of positive probability under `p N` and has
`-∑ r(b) log p(b) ≤ -∑ p(b) log p(b)`: the duration of the codeword of `b` is bounded in terms of
`log p(b)⁻¹`. -/
theorem exists_forall_meanDuration_le {p : (N : ℕ) → (Fin N → α) → ℝ}
    (hprob : ∀ N, (∀ b, 0 ≤ p N b) ∧ ∑ b, p N b = 1) {H : ℝ}
    (hlimH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) {C : ℝ} (hC : ch.HasCapacity C)
    (hHC : H < C) :
    ∃ (N : ℕ) (enc : (Fin N → α) → List A) (q : Q), 1 ≤ N ∧
      ∀ r : (Fin N → α) → ℝ, (∀ b, 0 ≤ r b) ∧ ∑ b, r b = 1 → (∀ b, 0 < r b → 0 < p N b) →
        -∑ b, r b * Real.log (p N b) ≤ entropy (p N) →
          ∃ c : ch.BlockCode r, c.enc = enc ∧ c.start = q ∧ c.meanDuration ≤ N := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH : 0 ≤ H := ge_of_tendsto' hlimH fun N ↦ div_nonneg (entropy_nonneg (hprob N))
    (Nat.cast_nonneg N)
  have hCpos : 0 < C := hH.trans_lt hHC
  -- the choice of the margin `lam`
  obtain ⟨lam, hrate, hlam⟩ : ∃ lam : ℝ,
      H / Real.log 2 * (Real.log 2 / C + lam) < 1 ∧ 0 < lam := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ H / Real.log 2 * (Real.log 2 / C + lam)) 0 := by
      fun_prop
    have h0 : H / Real.log 2 * (Real.log 2 / C + 0) < 1 := by
      rw [show H / Real.log 2 * (Real.log 2 / C + 0) = H / C by field_simp; ring, div_lt_one hCpos]
      exact hHC
    exact ((hcont.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨q, k, T, φ, hk, hT, hTle, hφ, hφq, hφT⟩ := exists_groupCode hC hCpos hlam
  set E := Real.log 2 / C + lam
  have hE : 0 < E := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ (((1 + k : ℝ) / N) + lawBlockEntropy p N / Real.log 2) * E)
      atTop (𝓝 (H / Real.log 2 * E)) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 + k : ℝ)).add
      (hlimH.div_const (Real.log 2))
    rw [zero_add] at h1
    exact h1.mul_const E
  obtain ⟨N, hN, hN1⟩ := ((hlim.eventually_lt_const hrate).and (eventually_ge_atTop 1)).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := hprob N
  obtain ⟨e, he⟩ := exists_antitone_equiv fun b : {b // 0 < p N b} ↦ p N b
  obtain ⟨c, -, hc⟩ := exists_shannonBlockCode (ch := ch) hp e he hk hT hφ hφq hφT
  refine ⟨N, c.enc, c.start, hN1, fun r hr hrp hlog ↦ ⟨c.ofSupport hrp, rfl, rfl, ?_⟩⟩
  refine (sum_mul_duration_le hp hr hrp hk hTle e fun s ↦ (hc s).2).trans ?_
  rw [← sum_mul, ← neg_mul]
  have h1 : (((1 + k : ℝ) / N) + lawBlockEntropy p N / Real.log 2) * E * N =
      (1 + k) * E + entropy (p N) * (E / Real.log 2) := by
    rw [lawBlockEntropy]
    field_simp
  calc _ ≤ (1 + k) * E + entropy (p N) * (E / Real.log 2) := by gcongr
    _ = _ := h1.symm
    _ ≤ 1 * N := mul_le_mul_of_nonneg_right hN.le hN'.le
    _ = N := one_mul _

end BlockCode

end ConstrainedChannel

end InformationTheory
