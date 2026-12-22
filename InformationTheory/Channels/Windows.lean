module

public import InformationTheory.Channels.LargeNumbers
public import Mathlib.Data.Fintype.Vector

/-! # Windows of letters of a hidden Markov kernel

The window kernel `K.window k` of a hidden Markov kernel `K` carries in its state, besides the
state of `K`, the last `k` letters emitted (at the start, any window `u₀`); it emits the pair of
the window and the next letter of `K`. Its letters are the windows of `k + 1` consecutive letters
of `K`, so that a function of `k + 1` consecutive letters of `K` is a function of the letters of
the window kernel, to which the law of large numbers applies.

## Main definitions

* `InformationTheory.shiftIn`, `InformationTheory.windowsFrom`, `InformationTheory.shiftAll`
* `HMMKernel.window`

## Main results

* `HMMKernel.window_emitTo`: the window kernel emits the windows of the letters of `K`.
* `HMMKernel.window_stateMatrix_pow`: after `k` steps the window is the last `k` letters,
  whatever it was.
* `HMMKernel.window_eq_of_isStationary`: the stationary law of the window kernel.
* `HMMKernel.window_mean`: the stationary mean of a function of the windows.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

variable {L : Type*} {k : ℕ}

/-- The window `u` of `k` letters, with its oldest letter dropped and `l` appended. -/
def shiftIn (u : List.Vector L k) (l : L) : List.Vector L k :=
  ⟨(u.toList ++ [l]).tail, by simp⟩

/-- The windows met along the letters `w`, starting from the window `u`, paired with the letters. -/
def windowsFrom : List.Vector L k → List L → List (List.Vector L k × L)
  | _, [] => []
  | u, l :: w => (u, l) :: windowsFrom (shiftIn u l) w

/-- The window after the letters `w`, starting from the window `u`. -/
def shiftAll : List.Vector L k → List L → List.Vector L k
  | u, [] => u
  | u, l :: w => shiftAll (shiftIn u l) w

theorem map_snd_windowsFrom (u : List.Vector L k) (w : List L) :
    (windowsFrom u w).map Prod.snd = w := by
  induction w generalizing u with
  | nil => rfl
  | cons l w ih => simp [windowsFrom, ih]

theorem toList_shiftAll (u : List.Vector L k) (w : List L) :
    (shiftAll u w).toList = (u.toList ++ w).drop w.length := by
  induction w generalizing u with
  | nil => simp [shiftAll]
  | cons l w ih =>
    rw [shiftAll, ih]
    simp only [shiftIn, List.Vector.toList_mk, List.length_cons]
    rw [List.drop_add_one_eq_tail_drop, List.tail_drop]
    rcases hu : u.toList with _ | ⟨a, t⟩
    · simp
    · simp [List.drop_append]

theorem length_windowsFrom (u : List.Vector L k) (w : List L) :
    (windowsFrom u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons l w ih => simp [windowsFrom, ih]

/-- The windows met along the letters `w`, as a sequence indexed by the places of `w`. -/
def windowSeq {N : ℕ} (u : List.Vector L k) (w : Fin N → L) : Fin N → List.Vector L k × L :=
  fun i ↦ (windowsFrom u (List.ofFn w))[(i : ℕ)]'(by simp [length_windowsFrom])

theorem ofFn_windowSeq {N : ℕ} (u : List.Vector L k) (w : Fin N → L) :
    List.ofFn (windowSeq u w) = windowsFrom u (List.ofFn w) := by
  apply List.ext_getElem (by simp [length_windowsFrom])
  intro i h1 h2
  simp [windowSeq]

theorem snd_windowSeq {N : ℕ} (u : List.Vector L k) (w : Fin N → L) (i : Fin N) :
    (windowSeq u w i).2 = w i := by
  have h := congrArg (fun l ↦ l[(i : ℕ)]?) (map_snd_windowsFrom u (List.ofFn w))
  simp only [List.getElem?_map, List.getElem?_ofFn] at h
  simp only [windowSeq]
  rw [List.getElem?_eq_getElem (by simp [length_windowsFrom])] at h
  simpa using h

/-- A sequence of pairs is the sequence of the windows of its letters when its list is. -/
theorem eq_windowSeq_iff {N : ℕ} (u : List.Vector L k) (W : Fin N → List.Vector L k × L) :
    List.ofFn W = windowsFrom u (List.ofFn fun i ↦ (W i).2) ↔
      W = windowSeq u fun i ↦ (W i).2 := by
  rw [← ofFn_windowSeq]
  exact List.ofFn_inj

namespace HMMKernel

variable {V : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] (K : HMMKernel V L)
  (k : ℕ)

/-- The window kernel: in the state `(v, u)`, the pair `(u, l)` of the window and the next letter is
emitted with the probability `K.prob v l v'` of `l` and of the next state `v'`, and the window
moves to `shiftIn u l`. -/
noncomputable def window : HMMKernel (V × List.Vector L k) (List.Vector L k × L) where
  prob z W z' := if W.1 = z.2 ∧ z'.2 = shiftIn z.2 W.2 then K.prob z.1 W.2 z'.1 else 0
  prob_nonneg z W z' := by
    split_ifs
    · exact K.prob_nonneg _ _ _
    · exact le_rfl
  sum_prob z := by
    rw [Fintype.sum_prod_type, sum_eq_single z.2 (fun u _ hu ↦ by simp [hu]) (by simp)]
    simp only [true_and]
    refine (sum_congr rfl fun l _ ↦ ?_).trans (K.sum_prob z.1)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v' _ ↦ ?_
    rw [sum_eq_single (shiftIn z.2 l) (fun u _ hu ↦ by simp [hu]) (by simp)]
    simp

/-- **The window kernel emits the windows of the letters of `K`**: along a list of pairs, only the
windows met along its letters are emitted, and the window at the end is the last `k` letters. -/
theorem window_emitTo (v : V) (u : List.Vector L k) (Ws : List (List.Vector L k × L)) (v' : V)
    (u' : List.Vector L k) :
    (K.window k).emitTo (v, u) Ws (v', u') =
      if Ws = windowsFrom u (Ws.map Prod.snd) ∧ u' = shiftAll u (Ws.map Prod.snd) then
        K.emitTo v (Ws.map Prod.snd) v' else 0 := by
  induction Ws generalizing v u with
  | nil =>
    simp only [emitTo, List.map_nil, windowsFrom, shiftAll, true_and, Prod.mk.injEq]
    by_cases h1 : v = v' <;> by_cases h2 : u = u' <;> simp [h1, h2]
    exact fun h ↦ h2 h.symm
  | cons W Ws ih =>
    obtain ⟨u'', l⟩ := W
    rw [emitTo, Fintype.sum_prod_type]
    simp_rw [ih]
    have hp : ∀ x x₁, (K.window k).prob (v, u) (u'', l) (x, x₁) =
        if u'' = u ∧ x₁ = shiftIn u l then K.prob v l x else 0 := fun _ _ ↦ rfl
    simp only [hp, List.map_cons, windowsFrom, shiftAll, List.cons.injEq, Prod.mk.injEq]
    by_cases h : u'' = u
    · subst h
      simp only [true_and]
      have h2 : ∀ x : V, ∑ x₁ : List.Vector L k, (if x₁ = shiftIn u'' l then K.prob v l x else 0) *
          (if Ws = windowsFrom x₁ (List.map Prod.snd Ws) ∧
            u' = shiftAll x₁ (List.map Prod.snd Ws) then K.emitTo x (List.map Prod.snd Ws) v'
            else 0) =
          K.prob v l x * (if Ws = windowsFrom (shiftIn u'' l) (List.map Prod.snd Ws) ∧
            u' = shiftAll (shiftIn u'' l) (List.map Prod.snd Ws) then
            K.emitTo x (List.map Prod.snd Ws) v' else 0) := fun x ↦ by
        rw [sum_eq_single (shiftIn u'' l) (fun u₁ _ hu ↦ by simp [hu]) (by simp)]
        simp
      refine (sum_congr rfl fun x _ ↦ h2 x).trans ?_
      by_cases hC : Ws = windowsFrom (shiftIn u'' l) (List.map Prod.snd Ws) ∧
          u' = shiftAll (shiftIn u'' l) (List.map Prod.snd Ws)
      · simp only [ite_eq_left hC]
        rfl
      · simp only [ite_eq_right hC, mul_zero, sum_const_zero]
    · simp [h]

theorem window_emitFrom (v : V) (u : List.Vector L k) (Ws : List (List.Vector L k × L)) :
    (K.window k).emitFrom (v, u) Ws =
      if Ws = windowsFrom u (Ws.map Prod.snd) then K.emitFrom v (Ws.map Prod.snd) else 0 := by
  rw [emitFrom_eq_sum_emitTo, Fintype.sum_prod_type]
  simp_rw [window_emitTo, ite_and]
  by_cases hA : Ws = windowsFrom u (Ws.map Prod.snd)
  · simp only [ite_eq_left hA]
    rw [emitFrom_eq_sum_emitTo]
    refine sum_congr rfl fun v' _ ↦ ?_
    simp
  · simp [ite_eq_right hA]

/-- The law of the initial state of the window kernel: the state of `K` with the law `ν`, and the
window `u₀`. -/
def windowInit (ν : V → ℝ) (u₀ : List.Vector L k) : V × List.Vector L k → ℝ :=
  fun z ↦ if z.2 = u₀ then ν z.1 else 0

omit [DecidableEq V] in
theorem windowInit_isProb {ν : V → ℝ} (hν : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1)
    (u₀ : List.Vector L k) :
    (∀ z, 0 ≤ windowInit k ν u₀ z) ∧ ∑ z, windowInit k ν u₀ z = 1 := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [windowInit]
    split_ifs
    · exact hν.1 _
    · exact le_rfl
  · simp [windowInit, Fintype.sum_prod_type, hν.2]

/-- The letters of the window kernel are the windows of the letters of `K`: a mean over the window
kernel is a mean over the letters of `K`. -/
theorem sum_window_law (ν : V → ℝ) (u₀ : List.Vector L k) {N : ℕ}
    (F : (Fin N → List.Vector L k × L) → ℝ) :
    ∑ W, F W * (K.window k).law (windowInit k ν u₀) N W =
      ∑ w, F (windowSeq u₀ w) * K.law ν N w := by
  have hlaw : ∀ W, (K.window k).law (windowInit k ν u₀) N W =
      if W = windowSeq u₀ (fun i ↦ (W i).2) then K.law ν N (fun i ↦ (W i).2) else 0 := by
    intro W
    have hm : (List.ofFn W).map Prod.snd = List.ofFn (fun i ↦ (W i).2) := by
      rw [List.map_ofFn]; rfl
    simp only [law, windowInit, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, window_emitFrom, hm]
    by_cases h : List.ofFn W = windowsFrom u₀ (List.ofFn fun i ↦ (W i).2)
    · simp only [ite_eq_left ((eq_windowSeq_iff u₀ W).1 h), ite_eq_left h]
    · simp only [ite_eq_right (fun h' ↦ h ((eq_windowSeq_iff u₀ W).2 h')), ite_eq_right h,
        mul_zero, sum_const_zero]
  simp_rw [hlaw]
  rw [← Finset.sum_fiberwise univ (fun W : Fin N → List.Vector L k × L ↦ fun i ↦ (W i).2)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_eq_single_of_mem (windowSeq u₀ w) (by simp [mem_filter, funext_iff, snd_windowSeq])]
  · have : (fun i ↦ (windowSeq u₀ w i).2) = w := funext fun i ↦ snd_windowSeq u₀ w i
    simp [this]
  · intro W hW hne
    have hW' : (fun i ↦ (W i).2) = w := (mem_filter.1 hW).2
    rw [hW', ite_eq_right hne, mul_zero]

omit [Fintype L] [DecidableEq L] in
theorem shiftAll_ofFn (u : List.Vector L k) (w : Fin k → L) :
    shiftAll u (List.ofFn w) = List.Vector.ofFn w := by
  apply List.Vector.toList_injective
  rw [toList_shiftAll, List.Vector.toList_ofFn, List.length_ofFn]
  exact List.drop_left' (by simp)

/-- **After `k` steps the window is the last `k` letters**, whatever it was. -/
theorem window_stateMatrix_pow (v : V) (u : List.Vector L k) (v' : V) (u' : List.Vector L k) :
    ((K.window k).stateMatrix ^ k) (v, u) (v', u') = K.emitTo v u'.toList v' := by
  rw [← sum_emitTo]
  simp_rw [window_emitTo]
  rw [← Finset.sum_fiberwise univ (fun W : Fin k → List.Vector L k × L ↦ fun i ↦ (W i).2)]
  have hm : ∀ W : Fin k → List.Vector L k × L,
      (List.ofFn W).map Prod.snd = List.ofFn (fun i ↦ (W i).2) := fun W ↦ by
    rw [List.map_ofFn]; rfl
  simp only [hm]
  have hfib : ∀ w : Fin k → L, (∑ W with (fun i ↦ (W i).2) = w,
      if List.ofFn W = windowsFrom u (List.ofFn fun i ↦ (W i).2) ∧
        u' = shiftAll u (List.ofFn fun i ↦ (W i).2) then
        K.emitTo v (List.ofFn fun i ↦ (W i).2) v' else 0) =
      if u' = List.Vector.ofFn w then K.emitTo v (List.ofFn w) v' else 0 := by
    intro w
    rw [sum_eq_single_of_mem (windowSeq u w) (by simp [mem_filter, funext_iff, snd_windowSeq])]
    · have h1 : (fun i ↦ (windowSeq u w i).2) = w := funext fun i ↦ snd_windowSeq u w i
      simp only [h1, ofFn_windowSeq, true_and, shiftAll_ofFn]
    · intro W hW hne
      have hW' : (fun i ↦ (W i).2) = w := (mem_filter.1 hW).2
      rw [hW']
      refine ite_eq_right fun h ↦ hne ?_
      rw [← hW']
      exact (eq_windowSeq_iff u W).1 (hW' ▸ h.1)
  simp_rw [hfib]
  rw [sum_eq_single (fun i ↦ u'.get i) (fun w _ hw ↦ ?_) (by simp)]
  · simp only [List.Vector.ofFn_get, ite_true]
    congr 1
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  · refine ite_eq_right fun h ↦ hw ?_
    rw [h]
    funext i
    simp

omit [DecidableEq V] in
theorem window_stateMatrix_apply (v : V) (u : List.Vector L k) (v' : V) (u' : List.Vector L k) :
    (K.window k).stateMatrix (v, u) (v', u') =
      ∑ l, if u' = shiftIn u l then K.prob v l v' else 0 := by
  simp only [stateMatrix, Fintype.sum_prod_type]
  rw [sum_eq_single u (fun u'' _ hu ↦ sum_eq_zero fun l _ ↦ by simp [window, hu]) (by simp)]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [window]
omit [DecidableEq V] in

theorem sum_window_stateMatrix (v : V) (u : List.Vector L k) (v' : V) :
    ∑ u', (K.window k).stateMatrix (v, u) (v', u') = K.stateMatrix v v' := by
  simp_rw [window_stateMatrix_apply]
  rw [Finset.sum_comm]
  simp [stateMatrix]

theorem sum_window_stateMatrix_pow (t : ℕ) (v : V) (u : List.Vector L k) (v' : V) :
    ∑ u', ((K.window k).stateMatrix ^ t) (v, u) (v', u') = (K.stateMatrix ^ t) v v' := by
  induction t generalizing v' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : v = v' <;> simp [h]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v'' _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, sum_window_stateMatrix, ← sum_mul, ih]

/-- **The stationary law of the window kernel.** When every stationary law of `K` carried by the
states reachable from `ν₀` is `π`, every stationary law of the window kernel carried by the states
reachable from `(ν₀, u₀)` is the law of the state and of the last `k` letters from `π`. -/
theorem window_eq_of_isStationary {ν₀ π : V → ℝ}
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    (u₀ : List.Vector L k) (ν : V × List.Vector L k → ℝ)
    (hν : MarkovChain.IsStationary (K.window k).stateMatrix ν ∧
      ∀ z, 0 < ν z → ∃ z₀ t, 0 < windowInit k ν₀ u₀ z₀ ∧ 0 < ((K.window k).stateMatrix ^ t) z₀ z) :
    ν = fun z ↦ ∑ v, π v * K.emitTo v z.2.toList z.1 := by
  obtain ⟨⟨hν0, hν1, hνP⟩, hreach⟩ := hν
  set νV : V → ℝ := fun v ↦ ∑ u, ν (v, u) with hνV
  have hst : MarkovChain.IsStationary K.stateMatrix νV := by
    refine ⟨fun v ↦ sum_nonneg fun u _ ↦ hν0 _, by rw [← hν1, Fintype.sum_prod_type], ?_⟩
    funext v'
    have h := fun u' ↦ congrFun hνP (v', u')
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] at h
    simp only [hνV, Matrix.vecMul, dotProduct, ← h]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, sum_window_stateMatrix]
  have hsupp : ∀ v, 0 < νV v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v := by
    intro v hv
    obtain ⟨u, -, hu⟩ := (sum_pos_iff_of_nonneg fun u _ ↦ hν0 (v, u)).1 hv
    obtain ⟨⟨v₀, u₁⟩, t, h0, ht⟩ := hreach _ hu
    have hu₁ : u₁ = u₀ := by
      by_contra h
      simp [windowInit, h] at h0
    subst hu₁
    refine ⟨v₀, t, by simpa [windowInit] using h0, ?_⟩
    rw [← sum_window_stateMatrix_pow]
    exact lt_of_lt_of_le ht (single_le_sum (f := fun u' ↦
      ((K.window k).stateMatrix ^ t) (v₀, u₁) (v, u'))
      (fun u' _ ↦ Matrix.nonneg_of_mem_rowStochastic
        (pow_mem (K.window k).stateMatrix_mem_rowStochastic t)) (mem_univ u))
  have hπ := hone νV ⟨hst, hsupp⟩
  have hpow : ∀ t, Matrix.vecMul ν ((K.window k).stateMatrix ^ t) = ν := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hνP]
  funext z
  obtain ⟨v', u'⟩ := z
  rw [← congrFun (hpow k) (v', u')]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, window_stateMatrix_pow, ← sum_mul]
  rw [← hπ]

omit [DecidableEq V] in
theorem window_nextMean (f : List.Vector L k × L → ℝ) (v : V) (u : List.Vector L k) :
    (K.window k).nextMean f (v, u) = ∑ l, (∑ v'', K.prob v l v'') * f (u, l) := by
  simp only [nextMean, Fintype.sum_prod_type]
  rw [sum_eq_single u (fun u'' _ hu ↦ sum_eq_zero fun l _ ↦ sum_eq_zero fun v'' _ ↦
    sum_eq_zero fun u' _ ↦ by simp [window, hu]) (by simp)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun v'' _ ↦ ?_
  rw [sum_eq_single (shiftIn u l) (fun u' _ hu ↦ by simp [window, hu]) (by simp)]
  simp [window]

/-- **The stationary mean of a function of the windows**: the mean of `f (u, l)` over the windows of
`k + 1` consecutive letters of `K` from the law `π`. -/
theorem window_mean (π : V → ℝ) (f : List.Vector L k × L → ℝ) :
    ∑ z, (∑ v, π v * K.emitTo v z.2.toList z.1) * (K.window k).nextMean f z =
      ∑ u : List.Vector L k, ∑ l, f (u, l) * ∑ v, π v * K.emitFrom v (u.toList ++ [l]) := by
  simp only [Fintype.sum_prod_type, window_nextMean]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  have hR : ∀ l, f (u, l) * ∑ v, π v * K.emitFrom v (u.toList ++ [l]) =
      ∑ v, ∑ v', π v * K.emitTo v u.toList v' * ((∑ v'', K.prob v' l v'') * f (u, l)) := by
    intro l
    simp only [emitFrom_append, emitFrom, mul_one, mul_sum, sum_mul]
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun v' _ ↦ sum_congr rfl fun v'' _ ↦ by ring
  simp_rw [hR]
  calc ∑ v' : V, (∑ v, π v * K.emitTo v u.toList v') * ∑ l, (∑ v'', K.prob v' l v'') * f (u, l)
      = ∑ v' : V, ∑ v : V, ∑ l : L,
          π v * K.emitTo v u.toList v' * ((∑ v'', K.prob v' l v'') * f (u, l)) := by
        refine sum_congr rfl fun v' _ ↦ ?_
        rw [sum_mul]
        exact sum_congr rfl fun v _ ↦ by rw [mul_sum]
    _ = ∑ v : V, ∑ v' : V, ∑ l : L,
          π v * K.emitTo v u.toList v' * ((∑ v'', K.prob v' l v'') * f (u, l)) :=
        Finset.sum_comm
    _ = ∑ v : V, ∑ l : L, ∑ v' : V,
          π v * K.emitTo v u.toList v' * ((∑ v'', K.prob v' l v'') * f (u, l)) :=
        sum_congr rfl fun v _ ↦ Finset.sum_comm
    _ = ∑ l : L, ∑ v : V, ∑ v' : V,
          π v * K.emitTo v u.toList v' * ((∑ v'', K.prob v' l v'') * f (u, l)) :=
        Finset.sum_comm

end HMMKernel

end InformationTheory
