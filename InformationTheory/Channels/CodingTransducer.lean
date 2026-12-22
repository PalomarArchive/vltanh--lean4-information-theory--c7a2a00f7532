module

public import InformationTheory.Channels.BlockSource
public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Coding.Transducer
public import Mathlib.Data.Set.Finite.List

/-! # The converse for transducers

A transmitter with a finite memory is a finite-state transducer: each letter of the message, in each
state, gives an output symbol or a sequence of output symbols, of any length (Shannon 1948, p. 400).
The symbols are sent one after the other over the channel, one per unit of time. While the
transmitter sends `N` symbols the source produces about `r N` letters, and the equivocation per unit
of time is the conditional entropy of these letters when the `N` symbols received are known, divided
by `N`. In the limit of long durations it is at least `r H - C`: "There is no method of encoding
which gives an equivocation less than `H - C`" (Shannon 1948, p. 411)
(`Transducer.le_liminf_equivocation`).

The letters that the transmitter has not sent yet, because it holds them back or falls behind the
source, count in the equivocation. So no assumption is made on the pace of the transmitter: if
the first `K` letters are sent within the first `N` symbols, with `K` about `r N`, the statement is
about them. What is assumed is that the transmitter goes on sending: for every `N`, long enough
messages give at least `N` symbols. This is so when no circuit of its states has only empty outputs
(`Transducer.le_length_outputFrom`), and in particular when no output is empty.

The proof is that of Shannon. The symbols sent form a finite-state source, whose states are the
state of the source, the state of the transducer and the symbols that wait to be sent
(`Transducer.exists_source_letterLaw_eq`). By the definition of `C` the first `N` symbols carry at
most `N (C + ε)`, for large `N`. The equivocation of a part of the message is at least its entropy
less what the symbols carry (`entropy_sub_mutualInfo_le_condEntropy`). To make this source, the
letters are read by groups of `D`, such that every group gives an output from every state that the
transducer can reach.

## Main definitions

* `Transducer.messageLaw`: the joint law of the letters and of the symbols received.
* `Transducer.equivocation`

## Main results

* `Transducer.le_length_outputFrom`
* `Transducer.exists_source_letterLaw_eq`: what a transducer sends is a finite-state source, symbol
  by symbol.
* `InformationTheory.entropy_sub_mutualInfo_le_condEntropy`
* `Transducer.le_liminf_equivocation`: the converse for transducers.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- **The equivocation of a part of the message.** The message `(v, u)`, of law `P`, is sent as the
input `φ (v, u)` over the channel `K`. The equivocation of the part `u` is at least its entropy less
the rate of transmission of the inputs: the equivocation of the whole message is the entropy of the
message less this rate, and the entropy of `v` when `u` and the output are known is at most its
entropy when `u` is known. -/
theorem entropy_sub_mutualInfo_le_condEntropy {V U X' Y' : Type*} [Fintype V] [Fintype U]
    [Fintype X'] [Fintype Y'] [DecidableEq X'] {P : V × U → ℝ}
    (hP : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1) (φ : V × U → X') {K : X' → Y' → ℝ}
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    entropy (fun u ↦ ∑ v, P (v, u)) -
        mutualInfo (fun xy : X' × Y' ↦ (∑ w with φ w = xy.1, P w) * K xy.1 xy.2) ≤
      condEntropy (swapDist fun uy : U × Y' ↦ ∑ v, P (v, uy.1) * K (φ (v, uy.1)) uy.2) := by
  set p : Y' × V × U → ℝ := fun w ↦ P w.2 * K (φ w.2) w.1 with hp
  have hp0 : ∀ w, 0 ≤ p w := fun w ↦ mul_nonneg (hP.1 _) (hK0 _ _)
  have h1 := condEntropy_eq_add hp0
  have h2 : condEntropy p = entropy P -
      mutualInfo (fun xy : X' × Y' ↦ (∑ w with φ w = xy.1, P w) * K xy.1 xy.2) :=
    condEntropy_swap_channel hP φ hK0 hK1
  have h3 := condEntropy_le_condEntropy_sum (q := fun (y : Y') (u : U) (v : V) ↦ p (y, v, u))
    fun _ _ _ ↦ hp0 _
  have h4 : (fun w : U × V ↦ ∑ y, p (y, w.2, w.1)) = fun w ↦ P w.swap := funext fun w ↦ by
    simp only [hp, ← mul_sum, hK1, mul_one, Prod.swap]
  have h5 : condEntropy (fun w : U × V ↦ P w.swap) =
      entropy P - entropy (fun u ↦ ∑ v, P (v, u)) := by
    rw [condEntropy_eq_entropy_sub fun w ↦ hP.1 _]
    exact congrArg₂ _ (entropy_comp_equiv (Equiv.prodComm U V) P) rfl
  rw [h4, h5] at h3
  have h6 : (swapDist fun uy : U × Y' ↦ ∑ v, P (v, uy.1) * K (φ (v, uy.1)) uy.2) =
      fun w : Y' × U ↦ ∑ v, p (w.1, v, w.2) := rfl
  rw [h6]
  linarith

namespace Transducer

variable {A X Y S E M Q : Type*}

section Length

variable (T : Transducer A X M)

theorem outputFrom_cons (m : M) (a : A) (w : List A) :
    T.outputFrom m (a :: w) = T.out a m ++ T.outputFrom (T.next a m) w := by
  simp [outputFrom, blocksFrom]

theorem length_outputFrom_append (m : M) (w w' : List A) :
    (T.outputFrom m (w ++ w')).length =
      (T.outputFrom m w).length + (T.outputFrom (T.stateAfter m w) w').length := by
  rw [T.outputFrom_append, List.length_append]

/-- **A transducer without a circuit of empty outputs goes on sending**: `N |M|` letters give at
least `N` symbols, `M` being the set of its states. Among the states met while `|M|` letters are
read some state occurs twice, and the letters read in between give an output. -/
theorem le_length_outputFrom [Fintype M]
    (hT : ∀ (m : M) (w : List A), w ≠ [] → T.stateAfter m w = m → T.outputFrom m w ≠ []) (m : M)
    {N : ℕ} {w : List A} (hw : N * Fintype.card M ≤ w.length) :
    N ≤ (T.outputFrom m w).length := by
  -- a word of `|M|` letters has an output
  have h1 : ∀ (m : M) (u : List A), u.length = Fintype.card M →
      1 ≤ (T.outputFrom m u).length := fun m u hu ↦ by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card M + 1) ↦ T.stateAfter m (u.take i)) (by simp)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have hj : (j : ℕ) ≤ u.length := by omega
    have hsplit : u.take j = u.take i ++ (u.take j).drop i := by
      have h : u.take i = (u.take j).take i := by
        rw [List.take_take, min_eq_left (by exact_mod_cast hlt.le)]
      rw [h, List.take_append_drop]
    have hne : (u.take j).drop i ≠ [] := fun h ↦ by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_take, List.length_nil] at this
      have : (i : ℕ) < j := hlt
      omega
    have hret : T.stateAfter (T.stateAfter m (u.take i)) ((u.take j).drop i) =
        T.stateAfter m (u.take i) := by
      rw [← T.stateAfter_append, ← hsplit]
      exact heq.symm
    have h2 := List.length_pos_of_ne_nil (hT _ _ hne hret)
    have h3 := T.length_outputFrom_append m (u.take j) (u.drop j)
    rw [List.take_append_drop, hsplit, T.length_outputFrom_append] at h3
    omega
  induction N generalizing m w with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    rw [Nat.add_mul, one_mul] at hw
    have h2 := h1 m (w.take (Fintype.card M)) (by rw [List.length_take]; omega)
    have h3 := ih (T.stateAfter m (w.take (Fintype.card M))) (w := w.drop (Fintype.card M))
      (by rw [List.length_drop]; omega)
    have h4 := T.length_outputFrom_append m (w.take (Fintype.card M)) (w.drop (Fintype.card M))
    rw [List.take_append_drop] at h4
    omega

end Length

section Symbols

variable {U : Type*} [Fintype S] [Fintype M] [Fintype U] [Fintype X] [DecidableEq S]
  [DecidableEq M] [DecidableEq X]

/-- The symbols that wait to be sent. -/
private abbrev Waiting (X : Type*) (B : ℕ) := {l : List X // l.length ≤ B}

private noncomputable instance (B : ℕ) : Fintype (Waiting X B) :=
  (List.finite_length_le X B).fintype

/-- The symbol sent after the input `u` is read in the state `m` with no symbol waiting (`x₀` if the
output is empty), and the symbols that then wait. -/
private def firstSymbol (T : Transducer U X M) (x₀ : X) {B : ℕ}
    (hB : ∀ u m, (T.out u m).length ≤ B) (s' : S) (m : M) (u : U) : X × S × M × Waiting X B :=
  ((T.out u m).headD x₀, s', T.next u m, ⟨(T.out u m).tail, by
    rw [List.length_tail]; exact (Nat.sub_le _ _).trans (hB u m)⟩)

/-- The source of the symbols that the transducer sends when the hidden Markov kernel `K` drives it.
Its states are the state of `K`, the state of the transducer and the symbols that wait. The first of
the symbols that wait is sent; if there is none, the next letter of `K` is read. -/
private noncomputable def symbolKernel (K : HMMKernel S U) (T : Transducer U X M) (x₀ : X) {B : ℕ}
    (hB : ∀ u m, (T.out u m).length ≤ B) : HMMKernel (S × M × Waiting X B) X where
  prob
    | (s, m, ⟨[], _⟩), x, z' =>
        ∑ e : U × S, if (x, z') = firstSymbol T x₀ hB e.2 m e.1 then K.prob s e.1 e.2 else 0
    | (s, m, ⟨a :: l, h⟩), x, z' =>
        if (x, z') = (a, s, m, ⟨l, (Nat.le_succ _).trans h⟩) then 1 else 0
  prob_nonneg := by
    rintro ⟨s, m, ⟨_ | ⟨a, l⟩, h⟩⟩ x z'
    · exact sum_nonneg fun e _ ↦ by split_ifs; exacts [K.prob_nonneg _ _ _, le_rfl]
    · dsimp only
      split_ifs <;> norm_num
  sum_prob := by
    rintro ⟨s, m, ⟨_ | ⟨a, l⟩, h⟩⟩
    · dsimp only
      rw [← Fintype.sum_prod_type', Finset.sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [Fintype.sum_prod_type]
      exact K.sum_prob s
    · dsimp only
      rw [← Fintype.sum_prod_type']
      simp

private theorem symbolKernel_prob_nil (K : HMMKernel S U) (T : Transducer U X M) (x₀ : X) {B : ℕ}
    (hB : ∀ u m, (T.out u m).length ≤ B) (s : S) (m : M) (h : ([] : List X).length ≤ B) (x : X)
    (z' : S × M × Waiting X B) : (symbolKernel K T x₀ hB).prob (s, m, ⟨[], h⟩) x z' =
      ∑ e : U × S, if (x, z') = firstSymbol T x₀ hB e.2 m e.1 then K.prob s e.1 e.2 else 0 :=
  rfl

private theorem symbolKernel_prob_cons (K : HMMKernel S U) (T : Transducer U X M) (x₀ : X) {B : ℕ}
    (hB : ∀ u m, (T.out u m).length ≤ B) (s : S) (m : M) (a : X) (l : List X)
    (h : (a :: l).length ≤ B) (x : X) (z' : S × M × Waiting X B) :
    (symbolKernel K T x₀ hB).prob (s, m, ⟨a :: l, h⟩) x z' =
      if (x, z') = (a, s, m, ⟨l, (Nat.le_succ _).trans h⟩) then 1 else 0 :=
  rfl

private theorem sum_ite_pair_mul {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β] (x y : α)
    (p : β) (c : ℝ) (f : β → ℝ) :
    ∑ z, (if (x, z) = (y, p) then c else 0) * f z = if x = y then c * f p else 0 := by
  by_cases h : x = y <;> simp [h]

/-- The first `N` symbols of the source are the first `N` symbols of the output of the transducer on
`J ≥ N` letters, after the symbols that wait, when every letter gives an output. -/
private theorem emitFrom_symbolKernel (K : HMMKernel S U) (T : Transducer U X M) (x₀ : X) {B : ℕ}
    (hB : ∀ u m, (T.out u m).length ≤ B) {R : Set M}
    (hR : ∀ m ∈ R, ∀ u, T.out u m ≠ [] ∧ T.next u m ∈ R) (x : List X) :
    ∀ {J : ℕ}, x.length ≤ J → ∀ (s : S) {m : M}, m ∈ R → ∀ l : Waiting X B,
      (symbolKernel K T x₀ hB).emitFrom (s, m, l) x = ∑ w : Fin J → U,
        if (l.1 ++ T.outputFrom m (List.ofFn w)).take x.length = x then
          K.emitFrom s (List.ofFn w) else 0 := by
  induction x with
  | nil =>
    intro J _ s m _ l
    simp [HMMKernel.emitFrom, K.sum_emitFrom]
  | cons x xs ih =>
    rintro J hJ s m hm ⟨_ | ⟨a, l⟩, h⟩
    · -- the next letter is read
      obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by simp at hJ; omega⟩
      have hJ' : xs.length ≤ J := by simpa using hJ
      rw [sum_block_cons]
      simp only [HMMKernel.emitFrom, symbolKernel_prob_nil, sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ ?_
      obtain ⟨hne, hmR⟩ := hR m hm u
      obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil hne
      have hz : ∀ s' : S, firstSymbol T x₀ hB s' m u = (y, s', T.next u m, ⟨t, by
          have := hB u m; rw [hyt, List.length_cons] at this; omega⟩) := fun s' ↦ by
        simp [firstSymbol, hyt]
      simp only [hz, sum_ite_pair_mul, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        T.outputFrom_cons, hyt, List.nil_append, List.cons_append, List.length_cons,
        List.take_succ_cons, List.cons.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, true_and, HMMKernel.emitFrom, ih hJ' _ hmR, mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun w _ ↦ ?_
        split_ifs with h1
        · rfl
        · simp
      · simp [hxy, Ne.symm hxy]
    · -- a symbol waits
      have hJ' : xs.length ≤ J := by simp at hJ; omega
      simp only [HMMKernel.emitFrom, symbolKernel_prob_cons, sum_ite_pair_mul, one_mul,
        List.cons_append, List.length_cons, List.take_succ_cons, List.cons.injEq]
      by_cases hxa : x = a
      · subst hxa
        simp only [ite_true, true_and]
        exact ih hJ' s hm _
      · simp [hxa, Ne.symm hxa]

/-- The transducer that reads `D` letters at once. -/
private def ofBlocks (T : Transducer A X M) (D : ℕ) : Transducer (Fin D → A) X M where
  out u m := T.outputFrom m (List.ofFn u)
  next u m := T.stateAfter m (List.ofFn u)

omit [Fintype M] [Fintype X] [DecidableEq M] [DecidableEq X] in
private theorem outputFrom_ofBlocks (T : Transducer A X M) {D b : ℕ} (m : M)
    (w : Fin b → Fin D → A) : (T.ofBlocks D).outputFrom m (List.ofFn w) =
      T.outputFrom m (List.ofFn (flattenBlocks w)) := by
  induction b generalizing m with
  | zero =>
    have h : List.ofFn (flattenBlocks w) = [] := by
      rw [← List.length_eq_zero_iff, List.length_ofFn, Nat.zero_mul]
    rw [h]
    simp [outputFrom, blocksFrom]
  | succ b ih =>
    rw [List.ofFn_succ, outputFrom_cons, ofFn_flattenBlocks_succ, T.outputFrom_append]
    exact congrArg _ (ih _ _)

omit [Fintype M] [Fintype X] [DecidableEq M] [DecidableEq X] in
/-- When every long message gives a long signal, there is a number `D` of letters that give an
output from every state that the transducer can reach from `m₀`. -/
private theorem exists_outputFrom_ne_nil [Finite M] (T : Transducer A X M) {m₀ : M}
    (hT : ∀ N : ℕ, ∃ L : ℕ, ∀ w : List A, L ≤ w.length → N ≤ (T.outputFrom m₀ w).length) :
    ∃ D : ℕ, 0 < D ∧ ∀ (v u : List A), D ≤ u.length → T.outputFrom (T.stateAfter m₀ v) u ≠ [] := by
  have h1 : ∀ m : M, ∃ D : ℕ, (∃ v, T.stateAfter m₀ v = m) →
      ∀ u : List A, D ≤ u.length → T.outputFrom m u ≠ [] := fun m ↦ by
    by_cases hm : ∃ v, T.stateAfter m₀ v = m
    · obtain ⟨v, rfl⟩ := hm
      obtain ⟨L, hL⟩ := hT ((T.outputFrom m₀ v).length + 1)
      refine ⟨L, fun _ u hu h ↦ ?_⟩
      have h2 := hL (v ++ u) (by rw [List.length_append]; omega)
      rw [T.length_outputFrom_append, h, List.length_nil] at h2
      omega
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose D hD using h1
  obtain ⟨D', hD'⟩ := (Set.finite_range D).bddAbove
  exact ⟨D' + 1, Nat.succ_pos _, fun v u hu ↦ hD _ ⟨v, rfl⟩ u
    ((hD' (Set.mem_range_self _)).trans ((Nat.le_succ _).trans hu))⟩

/-- **What a transducer sends is a finite-state source, symbol by symbol.** Let a transducer `T`,
started in the state `m₀`, be driven by a finite-state source `F` with the law `μ` of its initial
state, and let every long enough message give at least `N` symbols, for every `N`. Then a
finite-state source, with one symbol on each of its lines, produces the symbols that `T` sends: its
first `N` letters have the law of the first `N` symbols sent, whatever the number `L` of letters
read, if it is enough for `N` symbols. The states of this source are the state of `F`, the state of
`T` and the symbols that wait to be sent. -/
theorem exists_source_letterLaw_eq [Fintype E] [Fintype A] [DecidableEq A] (T : Transducer A X M)
    {m₀ : M} (hT : ∀ N : ℕ, ∃ L : ℕ, ∀ w : List A, L ≤ w.length → N ≤ (T.outputFrom m₀ w).length)
    (F : FiniteStateSource S E A) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) :
    ∃ (n m : ℕ) (G : FiniteStateSource (Fin n) (Fin m) X) (ν : Fin n → ℝ),
      ((∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) ∧ ∀ (N L : ℕ),
        (∀ w : Fin L → A, N ≤ (T.outputFrom m₀ (List.ofFn w)).length) → ∀ x : Fin N → X,
          G.letterLaw ν x = ∑ w : Fin L → A with
            (T.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x, F.letterLaw μ w := by
  obtain ⟨D, hD, hne⟩ := T.exists_outputFrom_ne_nil hT
  -- the letters and the symbols exist
  obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.trans_ne one_ne_zero)
  obtain ⟨a₀⟩ : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using F.hmmKernel.sum_prob s₁
  obtain ⟨x₀, -⟩ := List.exists_mem_of_ne_nil _ (hne [] (List.replicate D a₀) (by simp))
  -- the source of the symbols, when the letters are read `D` at a time
  set T' := T.ofBlocks D with hT'
  obtain ⟨B, hB⟩ : ∃ B, ∀ u m, (T'.out u m).length ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : (Fin D → A) × M ↦ (T'.out p.1 p.2).length).bddAbove
    exact ⟨B, fun u m ↦ hB ⟨(u, m), rfl⟩⟩
  set K : HMMKernel S (Fin D → A) := F.encodeKernel (id : (Fin D → A) → Fin D → A) with hK
  set G := (symbolKernel K T' x₀ hB).toSource with hG
  set ν : S × M × Waiting X B → ℝ := fun z ↦
    if z.2 = (m₀, ⟨[], Nat.zero_le _⟩) then μ z.1 else 0 with hν
  have hνp : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1 := by
    refine ⟨fun z ↦ by simp only [hν]; split_ifs; exacts [hμ.1 _, le_rfl], ?_⟩
    rw [Fintype.sum_prod_type]
    simp [hν, hμ.2]
  have hlaw : ∀ {J : ℕ} (w : Fin J → Fin D → A), K.law μ J w = F.letterLaw μ (flattenBlocks w) :=
    fun w ↦ by
      rw [hK, F.law_encodeKernel]
      simp only [id_eq, ← funext_iff]
      rw [filter_eq' univ w, ite_eq_left (mem_univ w), sum_singleton]
  -- the law of the first `N` symbols, when `J D` letters are read, `N ≤ J`
  have h1 : ∀ {N J : ℕ}, N ≤ J → ∀ x : Fin N → X, G.letterLaw ν x =
      ∑ w : Fin (J * D) → A with (T.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x,
        F.letterLaw μ w := fun {N J} hJ x ↦ by
    have hR : ∀ m ∈ {m | ∃ v, T.stateAfter m₀ v = m}, ∀ u : Fin D → A,
        T'.out u m ≠ [] ∧ T'.next u m ∈ {m | ∃ v, T.stateAfter m₀ v = m} := by
      rintro _ ⟨v, rfl⟩ u
      exact ⟨hne v _ (by simp), v ++ List.ofFn u, T.stateAfter_append _ _ _⟩
    have h2 : ∀ s, (symbolKernel K T' x₀ hB).emitFrom (s, m₀, ⟨[], Nat.zero_le _⟩) (List.ofFn x) =
        ∑ w : Fin J → Fin D → A, if (T'.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x then
          K.emitFrom s (List.ofFn w) else 0 := fun s ↦ by
      have h := emitFrom_symbolKernel K T' x₀ hB hR (List.ofFn x) (J := J) (by simpa using hJ) s
        (m := m₀) ⟨[], rfl⟩ ⟨[], Nat.zero_le _⟩
      simpa only [List.nil_append, List.length_ofFn] using h
    rw [hG, HMMKernel.letterLaw_toSource, HMMKernel.law, Fintype.sum_prod_type, sum_filter,
      ← sum_comp_flattenBlocks]
    calc _ = ∑ s, μ s * (symbolKernel K T' x₀ hB).emitFrom (s, m₀, ⟨[], Nat.zero_le _⟩)
          (List.ofFn x) := sum_congr rfl fun s _ ↦ by simp [hν]
      _ = ∑ w : Fin J → Fin D → A, if (T'.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x then
          K.law μ J w else 0 := by
          simp only [h2, mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun w _ ↦ ?_
          split_ifs
          · rfl
          · simp
      _ = _ := sum_congr rfl fun w _ ↦ by rw [hlaw, hT', T.outputFrom_ofBlocks]
  -- letters read in excess do not matter
  have h3 : ∀ {N L t : ℕ}, (∀ w : Fin L → A, N ≤ (T.outputFrom m₀ (List.ofFn w)).length) →
      ∀ x : Fin N → X, ∑ w : Fin (L + t) → A with
        (T.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x, F.letterLaw μ w =
      ∑ w : Fin L → A with (T.outputFrom m₀ (List.ofFn w)).take N = List.ofFn x,
        F.letterLaw μ w := fun {N L t} hL x ↦ by
    rw [sum_filter, sum_filter, ← (Fin.appendEquiv L t).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ ↦ ?_
    have h4 : ∀ v : Fin t → A, (T.outputFrom m₀ (List.ofFn (Fin.append w v))).take N =
        (T.outputFrom m₀ (List.ofFn w)).take N := fun v ↦ by
      rw [List.ofFn_fin_append, T.outputFrom_append, List.take_append_of_le_length (hL w)]
    have h5 := F.hmmKernel.sum_law_append_right μ (N := t) w
    simp only [← F.letterLaw_eq_law] at h5
    change ∑ v : Fin t → A, (if (T.outputFrom m₀ (List.ofFn (Fin.append w v))).take N = List.ofFn x
      then F.letterLaw μ (Fin.append w v) else 0) = _
    simp only [h4]
    split_ifs
    · exact h5
    · simp
  refine ⟨_, _, G.relabel (Fintype.equivFin _) (Fintype.equivFin _),
    fun z ↦ ν ((Fintype.equivFin _).symm z), ⟨fun z ↦ hνp.1 _, ?_⟩, fun N L hL x ↦ ?_⟩
  · rw [(Fintype.equivFin _).symm.sum_comp ν]
    exact hνp.2
  rw [FiniteStateSource.letterLaw_relabel, h1 (le_max_left N L) x]
  obtain ⟨t, ht⟩ : ∃ t, max N L * D = L + t :=
    Nat.exists_eq_add_of_le ((le_max_right N L).trans (Nat.le_mul_of_pos_right _ hD))
  rw [ht]
  exact h3 hL x

end Symbols

section Converse

variable [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X] [Fintype Y] [DecidableEq S]
  [DecidableEq A]

/-- The joint law of the first `K` letters of the message and of the first `N` symbols received. The
finite-state source `F`, with the law `μ` of its initial state, drives the transmitter `T`, started
in the state `m₀`; the symbols that `T` produces are sent one after the other over the channel `ch`,
whose initial state has the law `ρ`. The transmitter reads `L` letters after the first `K`; when
these `K + L` letters are enough for `N` symbols, further letters do not change the law. -/
noncomputable def messageLaw (T : Transducer A X M) (m₀ : M) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (K L N : ℕ) :
    (Fin K → A) × (Fin N → Y) → ℝ :=
  fun wy ↦ ∑ v : Fin L → A, F.letterLaw μ (Fin.append wy.1 v) *
    ∑ α, ρ α * ch.outputProbFrom α
      ((T.outputFrom m₀ (List.ofFn (Fin.append wy.1 v))).take N) (List.ofFn wy.2)

/-- The equivocation per unit of time: the conditional entropy of the first `K` letters of the
message when the first `N` symbols received are known, divided by the duration `N` of these
symbols. -/
noncomputable def equivocation (T : Transducer A X M) (m₀ : M) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (K L N : ℕ) : ℝ :=
  condEntropy (swapDist (T.messageLaw m₀ ch F μ ρ K L N)) / N

variable [Fintype M] [DecidableEq X] (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E A)
  (T : Transducer A X M)

/-- **The converse for transducers.** The capacity of the channel, from the law `ρ` of its initial
state, is `C`. A finite-state source of entropy `H` per letter, from the law `μ` of its initial
state, drives a transducer `T`, whose outputs may have different lengths. During the first `N`
symbols the source produces `κ N` letters, and `κ N / N` tends to `r`. After `L N` further letters
the transducer has produced at least `N` symbols, whatever the message; `L N = N |M|` is enough if
no circuit of the states has only empty outputs (`le_length_outputFrom`). Then the equivocation of
the `κ N` letters per unit of time is, in the limit of long durations, at least `r H - C`. -/
theorem le_liminf_equivocation {m₀ : M} {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} {κ L : ℕ → ℕ}
    (hκ : Tendsto (fun N : ℕ ↦ (κ N : ℝ) / N) atTop (𝓝 r))
    (hL : ∀ (N : ℕ) (w : Fin (κ N + L N) → A), N ≤ (T.outputFrom m₀ (List.ofFn w)).length) :
    r * H - C ≤ liminf (fun N : ℕ ↦ T.equivocation m₀ ch F μ ρ (κ N) (L N) N) atTop := by
  classical
  have hlaw := fun N ↦ F.hmmKernel.law_isProb hμ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  -- the symbols sent are produced by a finite-state source `G`
  obtain ⟨n, m, G, ν, hν, hG⟩ := T.exists_source_letterLaw_eq (m₀ := m₀) (fun N ↦
    ⟨κ N + L N, fun w hw ↦ by
      have h1 := hL N fun i ↦ w[(i : ℕ)]
      have h2 : List.ofFn (fun i : Fin (κ N + L N) ↦ w[(i : ℕ)]) = w.take (κ N + L N) := by
        refine List.ext_getElem (by simpa using hw) fun i _ _ ↦ by simp
      rw [h2] at h1
      have h3 := T.length_outputFrom_append m₀ (w.take (κ N + L N)) (w.drop (κ N + L N))
      rw [List.take_append_drop] at h3
      omega⟩) F hμ
  -- its rates of transmission are at most `C` in the limit
  set I : ℕ → ℝ := fun N ↦ mutualInfo (ch.jointLawFS G ν ρ N) / N with hIdef
  have hp := fun N ↦ ch.jointLawFS_isProb G hν hρ N
  have hbdd : IsBoundedUnder (· ≤ ·) atTop I :=
    isBoundedUnder_of ⟨_, fun N ↦ FiniteStateChannel.mutualInfo_div_le_log_card (hp N)⟩
  have hlimsup : limsup I atTop ≤ C := hC.1 (ch.limsup_mem_ratesAll G hν ρ)
  -- the channel of the first `N` symbols
  set W : (N : ℕ) → (Fin N → X) → (Fin N → Y) → ℝ := fun N x y ↦ ∑ α, ρ α * ch.blockProb α x y
    with hW
  have hW0 : ∀ N x y, 0 ≤ W N x y := fun N x y ↦
    sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.blockProb_nonneg _ _ _)
  have hW1 : ∀ N x, ∑ y, W N x y = 1 := fun N x ↦ by
    simp only [hW]
    rw [Finset.sum_comm]
    simp only [← mul_sum, ch.sum_blockProb, mul_one, hρ.2]
  set e : ℕ → ℝ := fun N ↦ entropy fun w : Fin (κ N) → A ↦ F.letterLaw μ w with he
  -- the law of the message, and the equivocation
  have hmarg : ∀ N (u : Fin (κ N) → A), ∑ v : Fin (L N) → A, F.letterLaw μ (Fin.append u v) =
      F.letterLaw μ u := fun N u ↦ by
    have := F.hmmKernel.sum_law_append_right μ (N := L N) u
    simpa only [← F.letterLaw_eq_law] using this
  have hkey : ∀ N, e N - mutualInfo (ch.jointLawFS G ν ρ N) ≤
        condEntropy (swapDist (T.messageLaw m₀ ch F μ ρ (κ N) (L N) N)) ∧
      condEntropy (swapDist (T.messageLaw m₀ ch F μ ρ (κ N) (L N) N)) ≤ e N := fun N ↦ by
    -- the first `N` symbols sent for the message `(v, u)`
    set φ : (Fin (L N) → A) × (Fin (κ N) → A) → Fin N → X := fun w i ↦
      (T.outputFrom m₀ (List.ofFn (Fin.append w.2 w.1)))[(i : ℕ)]'(i.2.trans_le (hL N _)) with hφ
    have hφ' : ∀ w, List.ofFn (φ w) = (T.outputFrom m₀ (List.ofFn (Fin.append w.2 w.1))).take N :=
      fun w ↦ List.ext_getElem (by
        rw [List.length_ofFn, List.length_take]
        exact (min_eq_left (hL N _)).symm) fun i _ _ ↦ by simp only [hφ, List.getElem_ofFn,
          List.getElem_take]
    set P : (Fin (L N) → A) × (Fin (κ N) → A) → ℝ := fun w ↦ F.letterLaw μ (Fin.append w.2 w.1)
      with hP
    have hPp : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1 := by
      refine ⟨fun w ↦ (hlaw _).1 _, ?_⟩
      rw [Fintype.sum_prod_type_right]
      simp only [hP, hmarg]
      exact (hlaw _).2
    have hmsg : T.messageLaw m₀ ch F μ ρ (κ N) (L N) N =
        fun uy ↦ ∑ v, P (v, uy.1) * W N (φ (v, uy.1)) uy.2 := by
      funext uy
      simp only [messageLaw, hP, hW, FiniteStateChannel.blockProb, hφ']
    have hPu : (fun u ↦ ∑ v, P (v, u)) = fun u : Fin (κ N) → A ↦ F.letterLaw μ u :=
      funext fun u ↦ hmarg N u
    constructor
    · have h := entropy_sub_mutualInfo_le_condEntropy hPp φ (hW0 N) (hW1 N)
      rw [← hmsg, hPu] at h
      refine le_trans (sub_le_sub_left (le_of_eq ?_) _) h
      congr 1
      funext xy
      rw [FiniteStateChannel.jointLawFS, hG N (κ N + L N) (hL N) xy.1]
      congr 1
      rw [sum_filter, sum_filter, ← (Fin.appendEquiv (κ N) (L N)).sum_comp,
        ← (Equiv.prodComm _ _).sum_comp]
      refine sum_congr rfl fun w _ ↦ ?_
      change (if φ w.swap = xy.1 then F.letterLaw μ (Fin.append w.1 w.2) else 0) =
        if (T.outputFrom m₀ (List.ofFn (Fin.append w.1 w.2))).take N = List.ofFn xy.1 then
          F.letterLaw μ (Fin.append w.1 w.2) else 0
      simp only [← List.ofFn_inj (f := φ w.swap), hφ' w.swap, Prod.fst_swap, Prod.snd_swap]
    · have h0 : ∀ uy, 0 ≤ T.messageLaw m₀ ch F μ ρ (κ N) (L N) N uy := fun uy ↦ by
        rw [hmsg]
        exact sum_nonneg fun v _ ↦ mul_nonneg (hPp.1 _) (hW0 _ _ _)
      have hfst : marginalFst (T.messageLaw m₀ ch F μ ρ (κ N) (L N) N) =
          fun u ↦ F.letterLaw μ u := by
        rw [hmsg, ← hPu]
        funext u
        simp only [marginalFst]
        rw [Finset.sum_comm]
        simp only [← mul_sum, hW1, mul_one]
      have hsum : ∑ uy, T.messageLaw m₀ ch F μ ρ (κ N) (L N) N uy = 1 := by
        rw [Fintype.sum_prod_type, ← (hlaw (κ N)).2]
        exact sum_congr rfl fun u _ ↦ congrFun hfst u
      have h1 := mutualInfo_nonneg ⟨h0, hsum⟩
      rw [mutualInfo, hfst] at h1
      linarith
  -- the entropy of the `κ N` letters, per unit of time
  have he0 : ∀ N, 0 ≤ e N := fun N ↦ entropy_nonneg (hlaw _)
  have hr0 : 0 ≤ r := ge_of_tendsto' hκ fun N ↦ by positivity
  have hlow : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, r * H - ε < e N / N := fun ε hε ↦ by
    rcases hr0.eq_or_lt with rfl | hr
    · refine .of_forall fun N ↦ ?_
      have : 0 ≤ e N / N := div_nonneg (he0 N) (Nat.cast_nonneg _)
      linarith
    · have hκ_top : Tendsto κ atTop atTop := by
        have h := hκ.pos_mul_atTop hr tendsto_natCast_atTop_atTop
        refine tendsto_natCast_atTop_iff.1 (h.congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with N hN
        field_simp
      have h := hκ.mul (hH.comp hκ_top)
      filter_upwards [h.eventually (lt_mem_nhds (sub_lt_self _ hε)), eventually_gt_atTop 0,
        hκ_top.eventually (eventually_gt_atTop 0)] with N hN hN0 hκ0
      refine hN.trans_eq ?_
      have : (κ N : ℝ) ≠ 0 := by exact_mod_cast hκ0.ne'
      simp only [Function.comp_apply, F.blockEntropy_eq, he]
      field_simp
  -- the bound in the limit
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      fun N : ℕ ↦ T.equivocation m₀ ch F μ ρ (κ N) (L N) N := by
    refine isCoboundedUnder_ge_of_eventually_le atTop
      (x := (r + 1) * Real.log (Fintype.card A)) ?_
    filter_upwards [hκ.eventually (gt_mem_nhds (lt_add_one r))] with N hN
    have h1 : e N ≤ κ N * Real.log (Fintype.card A) := by
      simpa using (entropy_le_log_card (hlaw (κ N))).1
    calc T.equivocation m₀ ch F μ ρ (κ N) (L N) N
        ≤ (κ N * Real.log (Fintype.card A)) / N :=
          div_le_div_of_nonneg_right ((hkey N).2.trans h1) (Nat.cast_nonneg _)
      _ = κ N / N * Real.log (Fintype.card A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.le (Real.log_natCast_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ N : ℕ in atTop, r * H - C - ε ≤ T.equivocation m₀ ch F μ ρ (κ N) (L N) N := by
    have hI : ∀ᶠ N in atTop, I N < C + ε / 2 := eventually_lt_of_limsup_lt (by linarith) hbdd
    filter_upwards [hI, hlow (ε / 2) (half_pos hε)] with N h1 h2
    have h3 : e N / N - I N ≤ T.equivocation m₀ ch F μ ρ (κ N) (L N) N := by
      rw [hIdef, ← sub_div]
      exact div_le_div_of_nonneg_right (hkey N).1 (Nat.cast_nonneg _)
    linarith
  linarith [le_liminf_of_le hcob hev]

end Converse

end Transducer

end InformationTheory
