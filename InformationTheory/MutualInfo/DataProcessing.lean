module

public import InformationTheory.MutualInfo.Partition
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Data processing for the mutual information

Operations applied to `x` or to `y`, whether functional or statistical, do not increase the mutual
information. A statistical operation on `y` is a Markov kernel `η` from `y` to `v`: the law of
`((x, y), v)` is `P ⊗ₘ η'`, with `η'` the kernel `(x, y) ↦ η y`, and the law of `(x, v)` its image.
For a chain `u → x → y → v` in which `x` is obtained from `u` by a kernel `κ₁`, `y` from `x` by the
channel `κ` and `v` from `y` by a kernel `κ₂`, the information between the ends is at most the
information through the channel: `I(u; v) ≤ I(x; y)`.

## Main statements

* `InformationTheory.mutualInfoMeasure_map_prodMap_le`: measurable functions of `x` and of `y`.
* `InformationTheory.mutualInfoMeasure_map_compProd_prodMkLeft_le`: a kernel applied to `y`.
* `InformationTheory.mutualInfoMeasure_map_compProd_prodMkLeft_snd_le`: a kernel from which `x` is
  drawn, `I(u; y) ≤ I(x; y)`.
* `InformationTheory.mutualInfoMeasure_compProd_comp_le`: the chain `u → x → y → v`.

## Proofs

For functions, the partitions of the values of `f` and `g` pull back to partitions of `x` and `y`
with the same cells, so that the supremum over partitions is over fewer pairs. For a kernel applied
to `y`, the joint law of `((x, y), v)` and the law in which `x` and `y` are independent come from
`P` and from `P_x × P_y` by the same kernel, which leaves the divergence unchanged, and dropping `y`
does not increase it. For `u → x → y`, the density of the law of `((u, x), y)` with respect to the
law in which `y` is independent of `(u, x)` is that of the law of `(x, y)`, so that the two
divergences agree, and dropping `x` does not increase the first.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Measurable functions of `x` and of `y` do not increase the mutual information. -/
theorem mutualInfoMeasure_map_prodMap_le (P : Measure (α × β)) [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfoMeasure (P.map (Prod.map f g)) ≤ mutualInfoMeasure P := by
  have hh := hf.prodMap hg
  rw [← iSupPartitionMutualInfo_eq, ← iSupPartitionMutualInfo_eq]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f' ↦ iSup_le fun g' ↦ iSup_le fun hf' ↦
    iSup_le fun hg' ↦ ?_
  have h : partitionMutualInfo (P.map (Prod.map f g)) f' g' =
      partitionMutualInfo P (f' ∘ f) (g' ∘ g) := by
    rw [partitionMutualInfo, partitionMutualInfo]
    congr 1
    ext ij
    exact map_measureReal_apply hh
      ((hf' (measurableSet_singleton _)).prod (hg' (measurableSet_singleton _)))
  rw [h]
  exact ofReal_partitionMutualInfo_le_iSup P (hf'.comp hf) (hg'.comp hg)

/-- A Markov kernel `η` applied to `y` does not increase the mutual information: if `v` is drawn
from `η y`, then `I(x; v) ≤ I(x; y)`. -/
theorem mutualInfoMeasure_map_compProd_prodMkLeft_le (P : Measure (α × β))
    [IsProbabilityMeasure P] (η : Kernel β γ) [IsMarkovKernel η] :
    mutualInfoMeasure ((P ⊗ₘ Kernel.prodMkLeft α η).map fun q ↦ (q.1.1, q.2)) ≤
      mutualInfoMeasure P := by
  have hh : Measurable fun q : (α × β) × γ ↦ (q.1.1, q.2) := by fun_prop
  have h1 : ((P ⊗ₘ Kernel.prodMkLeft α η).map fun q ↦ (q.1.1, q.2)).fst = P.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hh]
    conv_rhs => rw [← Measure.fst_compProd P (Kernel.prodMkLeft α η)]
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst]
    rfl
  have h2 : (P.fst.prod P.snd ⊗ₘ Kernel.prodMkLeft α η).map (fun q ↦ (q.1.1, q.2)) =
      P.fst.prod ((P ⊗ₘ Kernel.prodMkLeft α η).map fun q ↦ (q.1.1, q.2)).snd := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hη : Measurable fun y ↦ η y t := Kernel.measurable_coe η ht
    have h3 : (fun q : (α × β) × γ ↦ (q.1.1, q.2)) ⁻¹' (s ×ˢ t) =
        (s ×ˢ (Set.univ : Set β)) ×ˢ t := by ext; simp
    have h4 : (fun q : (α × β) × γ ↦ (q.1.1, q.2)) ⁻¹' (Prod.snd ⁻¹' t) =
        (Set.univ : Set (α × β)) ×ˢ t := by ext; simp
    rw [Measure.map_apply hh (hs.prod ht), h3, Measure.snd_apply ht,
      Measure.map_apply hh (measurable_snd ht), h4,
      Measure.compProd_apply_prod (hs.prod MeasurableSet.univ) ht,
      Measure.compProd_apply_prod MeasurableSet.univ ht, Measure.restrict_univ]
    simp only [Kernel.prodMkLeft_apply]
    have hη' : Measurable fun z : α × β ↦ η z.2 t := hη.comp measurable_snd
    rw [setLIntegral_prod _ hη'.aemeasurable, Measure.restrict_univ]
    dsimp only
    rw [setLIntegral_const, mul_comm, Measure.snd, lintegral_map hη measurable_snd]
  rw [mutualInfoMeasure, h1, ← h2, mutualInfoMeasure]
  exact (klDiv_map_le _ _ hh).trans_eq (klDiv_compProd_left _ _ _)

/-- If `x` is drawn from `κ₁ u` and `y` from `κ x`, the law of `(u, y)` is that of `u` followed by
the composition of the kernels. -/
private theorem map_compProd_prodMkLeft (μ : Measure α) [IsProbabilityMeasure μ]
    (κ₁ : Kernel α β) (κ : Kernel β γ) [IsMarkovKernel κ₁] [IsMarkovKernel κ] :
    μ ⊗ₘ (κ ∘ₖ κ₁) =
      ((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft α κ).map fun q ↦ (q.1.1, q.2) := by
  have hh : Measurable fun q : (α × β) × γ ↦ (q.1.1, q.2) := by fun_prop
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hκ : Measurable fun y ↦ κ y t := Kernel.measurable_coe κ ht
  have h3 : (fun q : (α × β) × γ ↦ (q.1.1, q.2)) ⁻¹' (s ×ˢ t) =
      (s ×ˢ (Set.univ : Set β)) ×ˢ t := by ext; simp
  rw [Measure.map_apply hh (hs.prod ht), h3,
    Measure.compProd_apply_prod (hs.prod MeasurableSet.univ) ht,
    Measure.compProd_apply_prod hs ht]
  simp only [Kernel.prodMkLeft_apply]
  have hκ' : Measurable fun z : α × β ↦ κ z.2 t := hκ.comp measurable_snd
  rw [Measure.setLIntegral_compProd hκ' hs MeasurableSet.univ]
  simp only [Kernel.comp_apply' _ _ _ ht, Measure.restrict_univ]

/-- If `y` is drawn from `κ x`, where `(u, x)` has the law `R`, then `I(u; y) ≤ I(x; y)`: the
information that `u` gives on `y` goes through `x`. -/
theorem mutualInfoMeasure_map_compProd_prodMkLeft_snd_le (R : Measure (α × β))
    [IsProbabilityMeasure R] (κ : Kernel β γ) [IsMarkovKernel κ] :
    mutualInfoMeasure ((R ⊗ₘ Kernel.prodMkLeft α κ).map fun q ↦ (q.1.1, q.2)) ≤
      mutualInfoMeasure (R.snd ⊗ₘ κ) := by
  by_cases hac : R.snd ⊗ₘ κ ≪ (R.snd ⊗ₘ κ).fst.prod (R.snd ⊗ₘ κ).snd
  swap
  · rw [mutualInfoMeasure, mutualInfoMeasure, klDiv_of_not_ac hac]
    exact le_top
  have hh : Measurable fun q : (α × β) × γ ↦ (q.1.1, q.2) := by fun_prop
  have hπ : Measurable fun q : (α × β) × γ ↦ (q.1.2, q.2) := by fun_prop
  rw [Measure.fst_compProd] at hac
  set M := R.snd ⊗ₘ κ with hM
  set N := R.snd.prod M.snd with hN
  set T := R ⊗ₘ Kernel.prodMkLeft α κ with hT
  set r := M.rnDeriv N with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv M N
  have hrπ : Measurable fun q : (α × β) × γ ↦ r (q.1.2, q.2) := hrm.comp hπ
  have hMr : N.withDensity r = M := Measure.withDensity_rnDeriv_eq M N hac
  -- the law of `(x, y)` when `(u, x)` and `y` are independent
  have hN' : (R.prod M.snd).map (fun q ↦ (q.1.2, q.2)) = N := by
    have h := Measure.map_prod_map R M.snd (measurable_snd (α := α) (β := β)) measurable_id
    rw [Measure.map_id] at h
    exact h.symm
  -- the density of the law of `((u, x), y)` is that of the law of `(x, y)`
  have hTr : T = (R.prod M.snd).withDensity fun q ↦ r (q.1.2, q.2) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have h1 : (fun x ↦ κ x t) =ᵐ[R.snd] fun x ↦ ∫⁻ y in t, r (x, y) ∂M.snd := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe κ ht)
        hrm.lintegral_prod_right' fun A hA _ ↦ ?_
      rw [← Measure.compProd_apply_prod hA ht, ← hM]
      conv_lhs => rw [← hMr]
      rw [withDensity_apply _ (hA.prod ht), hN, setLIntegral_prod _ hrm.aemeasurable]
    have h2 : ∀ᵐ z ∂R, κ z.2 t = ∫⁻ y in t, r (z.2, y) ∂M.snd :=
      ae_of_ae_map measurable_snd.aemeasurable h1
    rw [hT, Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
      setLIntegral_prod _ hrπ.aemeasurable]
    exact lintegral_congr_ae (ae_restrict_of_ae h2)
  have hfst : (T.map fun q ↦ (q.1.1, q.2)).fst = R.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hh]
    conv_rhs => rw [← Measure.fst_compProd R (Kernel.prodMkLeft α κ)]
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst]
    rfl
  have hTM : T.map (fun q ↦ (q.1.2, q.2)) = M := by
    ext A hA
    have h : M A = ∫⁻ z in A, r z ∂N := by rw [← withDensity_apply _ hA, hMr]
    rw [Measure.map_apply hπ hA, hTr, withDensity_apply _ (hπ hA), h, ← hN',
      setLIntegral_map hA hrm hπ]
  have hsnd : (T.map fun q ↦ (q.1.1, q.2)).snd = M.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hh, ← hTM, Measure.snd,
      Measure.map_map measurable_snd hπ]
    rfl
  have hprod : (R.prod M.snd).map (fun q ↦ (q.1.1, q.2)) = R.fst.prod M.snd := by
    have h := Measure.map_prod_map R M.snd (measurable_fst (α := α) (β := β)) measurable_id
    rw [Measure.map_id] at h
    exact h.symm
  have hTac : T ≪ R.prod M.snd := hTr ▸ withDensity_absolutelyContinuous _ _
  have hTrn : T.rnDeriv (R.prod M.snd) =ᵐ[R.prod M.snd] fun q ↦ r (q.1.2, q.2) := by
    conv_lhs => rw [hTr]
    exact Measure.rnDeriv_withDensity _ (hrm.comp hπ)
  rw [mutualInfoMeasure, hfst, hsnd, ← hprod, mutualInfoMeasure, hM, Measure.fst_compProd, ← hM]
  refine (klDiv_map_le _ _ hh).trans_eq ?_
  rw [klDiv_eq_lintegral_klFun_of_ac hTac, klDiv_eq_lintegral_klFun_of_ac hac]
  have hkl : Measurable fun z ↦ ENNReal.ofReal (klFun (r z).toReal) :=
    (measurable_klFun.comp hrm.ennreal_toReal).ennreal_ofReal
  have h : ∫⁻ z, ENNReal.ofReal (klFun (r z).toReal) ∂N =
      ∫⁻ q, ENNReal.ofReal (klFun (r (q.1.2, q.2)).toReal) ∂R.prod M.snd := by
    rw [← hN', lintegral_map hkl hπ]
  exact (lintegral_congr_ae (hTrn.mono fun q hq ↦ by simp only [hq])).trans h.symm

/-- **Data processing.** If `x` is obtained from `u` by the kernel `κ₁`, `y` from `x` by the
channel `κ`, and `v` from `y` by the kernel `κ₂`, then `I(u; v) ≤ I(x; y)`. -/
theorem mutualInfoMeasure_compProd_comp_le {U V X Y : Type*} [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure U)
    [IsProbabilityMeasure μ] (κ₁ : Kernel U X) (κ : Kernel X Y) (κ₂ : Kernel Y V)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ] [IsMarkovKernel κ₂] :
    mutualInfoMeasure (μ ⊗ₘ (κ₂ ∘ₖ (κ ∘ₖ κ₁))) ≤ mutualInfoMeasure ((κ₁ ∘ₘ μ) ⊗ₘ κ) := by
  have hh : Measurable fun q : (U × X) × Y ↦ (q.1.1, q.2) := by fun_prop
  have hh' : Measurable fun q : (U × Y) × V ↦ (q.1.1, q.2) := by fun_prop
  have h1 : μ ⊗ₘ (κ₂ ∘ₖ (κ ∘ₖ κ₁)) =
      (((μ ⊗ₘ κ₁) ⊗ₘ Kernel.prodMkLeft U κ).map (fun q ↦ (q.1.1, q.2)) ⊗ₘ
        Kernel.prodMkLeft U κ₂).map fun q ↦ (q.1.1, q.2) := by
    rw [← map_compProd_prodMkLeft, ← map_compProd_prodMkLeft]
  rw [h1, ← Measure.snd_compProd]
  exact (mutualInfoMeasure_map_compProd_prodMkLeft_le _ κ₂).trans
    (mutualInfoMeasure_map_compProd_prodMkLeft_snd_le _ κ)

end InformationTheory
